import Std

/-!
# 网络司法拍卖逐人通知、替代公示与优先购买权放弃

法源为《最高人民法院关于人民法院网络司法拍卖若干问题的规定》第十六条
（法释〔2016〕18号，2017 年 1 月 1 日起施行，
<https://www.court.gov.cn/zixun/xiangqing/24391.html>）。
《最高人民法院关于进一步规范网络司法拍卖工作的指导意见》
（2024 年 10 月 29 日印发，<https://www.court.gov.cn/fabu/xiangqing/448211.html>）
第 1 项和第 6 项所涉调查与披露属于相关工作要求。本模块的通知和弃权门槛来自第十六条。

输入仅涵盖普通民事执行中已列明的当事人及已知优先购买权人。
输入日序已按适用期间口径归一化。替代公示时长取竞买开始时已满的日数。
这是保守的证据观察点。开始时未满五日仅表示届时尚未证成，后续效果另核。
名单是否查明完整、竞价顺位和个案整体合法性由本模块范围外的规则处理。
-/

namespace CnLaw.Semantics.OnlineAuctionNotice

inductive RecipientRole where
  | partyOnly
  /-- 优先购买权人同时属于当事人时也用此项。 -/
  | knownPreemptionHolder
  deriving DecidableEq, Repr

inductive DirectMethod where
  | written
  | otherReasonableConfirmable
  | unverified
  deriving DecidableEq, Repr

structure DirectNotice where
  method : DirectMethod
  /-- 对该人的实际收悉日已有证据，缺失时为 `none`。 -/
  receivedDay : Option Nat
  deriving DecidableEq, Repr

structure PlatformPosting where
  unableToNotify : Bool
  onAuctionPlatform : Bool
  /-- 已在公示中说明无法通知该人的理由。 -/
  reasonDisclosed : Bool
  /-- 截至竞买开始，这份公示已满的日数。 -/
  completedDaysBeforeBidding : Option Nat
  deriving DecidableEq, Repr

inductive Participation where
  | participated
  | didNotParticipate
  | unknown
  deriving DecidableEq, Repr

structure RecipientEvidence where
  role : RecipientRole
  /-- 已确认本人书面明确放弃本次审查所涉权利。 -/
  expressWrittenWaiver : Bool
  directNotice : Option DirectNotice
  posting : Option PlatformPosting
  participation : Participation
  deriving DecidableEq, Repr

inductive NoticeOutcome where
  | excusedByWrittenWaiver
  | directNoticeEstablished
  | deemedNotifiedByPosting
  | noticeNotEstablished
  deriving DecidableEq, Repr

inductive PreemptionOutcome where
  | notApplicable
  | waivedInWriting
  | deemedWaived
  | waiverNotEstablished
  deriving DecidableEq, Repr

structure Assessment where
  notice : NoticeOutcome
  preemption : PreemptionOutcome
  deriving DecidableEq, Repr

/-- 第十六条第一款首句。用加法比较，保留公告日前三日的精确边界。 -/
def directNoticeEstablished (announcementDay : Nat) (evidence : Option DirectNotice) : Bool :=
  match evidence with
  | some ⟨.written, some day⟩
  | some ⟨.otherReasonableConfirmable, some day⟩ => decide (day + 3 ≤ announcementDay)
  | _ => false

/-- 第十六条第一款末句。须确认无法通知、平台公示、说明理由并公示满五日。 -/
def deemedNotifiedByPosting (evidence : Option PlatformPosting) : Bool :=
  match evidence with
  | some ⟨true, true, true, some days⟩ => decide (5 ≤ days)
  | _ => false

/-- 第十六条。书面明确放弃免除通知义务。其余情形逐人核实通知及参与竞买的事实。 -/
def assessRecipient (announcementDay : Nat) (evidence : RecipientEvidence) : Assessment :=
  let notice :=
    if evidence.expressWrittenWaiver then NoticeOutcome.excusedByWrittenWaiver
    else if directNoticeEstablished announcementDay evidence.directNotice then
      .directNoticeEstablished
    else if deemedNotifiedByPosting evidence.posting then .deemedNotifiedByPosting
    else .noticeNotEstablished
  let preemption :=
    match evidence.role, notice, evidence.participation with
    | .partyOnly, _, _ => PreemptionOutcome.notApplicable
    | .knownPreemptionHolder, .excusedByWrittenWaiver, _ => .waivedInWriting
    | .knownPreemptionHolder, .directNoticeEstablished, .didNotParticipate
    | .knownPreemptionHolder, .deemedNotifiedByPosting, .didNotParticipate => .deemedWaived
    | .knownPreemptionHolder, _, _ => .waiverNotEstablished
  ⟨notice, preemption⟩

/-- 保留每条证据对应的身份，输入由调用方按人归集。 -/
def assessRoster {Person : Type} (announcementDay : Nat)
    (roster : List (Person × RecipientEvidence)) : List (Person × Assessment) :=
  roster.map fun (person, evidence) => (person, assessRecipient announcementDay evidence)

theorem direct_notice_iff (announcementDay : Nat) (evidence : Option DirectNotice) :
    directNoticeEstablished announcementDay evidence = true ↔
      ∃ method day, evidence = some ⟨method, some day⟩ ∧
        (method = .written ∨ method = .otherReasonableConfirmable) ∧ day + 3 ≤ announcementDay := by
  cases evidence with
  | none => simp [directNoticeEstablished]
  | some evidence =>
    rcases evidence with ⟨method, receivedDay⟩
    cases method <;> cases receivedDay <;> simp [directNoticeEstablished]
    all_goals
      constructor
      · intro h
        exact ⟨_, _, ⟨rfl, rfl⟩, by simp, h⟩
      · rintro ⟨_, _, ⟨rfl, rfl⟩, _, h⟩
        exact h

theorem direct_notice_boundary (receivedDay announcementDay : Nat) (method : DirectMethod)
    (hMethod : method = .written ∨ method = .otherReasonableConfirmable) :
    directNoticeEstablished (receivedDay + 3) (some ⟨method, some receivedDay⟩) = true ∧
      (announcementDay < receivedDay + 3 →
        directNoticeEstablished announcementDay (some ⟨method, some receivedDay⟩) = false) := by
  rcases hMethod with rfl | rfl <;> simp [directNoticeEstablished]

theorem direct_notice_without_confirmed_receipt (announcementDay : Nat) (method : DirectMethod) :
    directNoticeEstablished announcementDay (some ⟨method, none⟩) = false := by
  cases method <;> rfl

theorem posting_iff (evidence : Option PlatformPosting) :
    deemedNotifiedByPosting evidence = true ↔
      ∃ days, evidence = some ⟨true, true, true, some days⟩ ∧ 5 ≤ days := by
  cases evidence with
  | none => simp [deemedNotifiedByPosting]
  | some evidence =>
    rcases evidence with ⟨unable, platform, reason, days⟩
    cases unable <;> cases platform <;> cases reason <;> cases days <;>
      simp [deemedNotifiedByPosting]

theorem posting_before_five_days (days : Nat) (hShort : days < 5) :
    deemedNotifiedByPosting (some ⟨true, true, true, some days⟩) = false := by
  simp [deemedNotifiedByPosting, Nat.not_le.mpr hShort]

theorem posting_at_five_days :
    deemedNotifiedByPosting (some ⟨true, true, true, some 5⟩) = true := by
  decide

theorem posting_defenses (unable platform reason : Bool) (days : Option Nat)
    (hMissing : unable = false ∨ platform = false ∨ reason = false ∨ days = none) :
    deemedNotifiedByPosting (some ⟨unable, platform, reason, days⟩) = false := by
  cases hPosting : deemedNotifiedByPosting (some ⟨unable, platform, reason, days⟩) with
  | false => rfl
  | true =>
    obtain ⟨_, hEvidence, _⟩ := (posting_iff _).mp hPosting
    cases hEvidence
    simp at hMissing

theorem written_waiver_excuses_notice (announcementDay : Nat) (evidence : RecipientEvidence)
    (hWritten : evidence.expressWrittenWaiver = true) :
    (assessRecipient announcementDay evidence).notice = .excusedByWrittenWaiver := by
  simp [assessRecipient, hWritten]

theorem written_preemption_waiver_iff (announcementDay : Nat) (evidence : RecipientEvidence) :
    (assessRecipient announcementDay evidence).preemption = .waivedInWriting ↔
      evidence.role = .knownPreemptionHolder ∧ evidence.expressWrittenWaiver = true := by
  cases hRole : evidence.role <;> cases hWritten : evidence.expressWrittenWaiver <;>
    cases hDirect : directNoticeEstablished announcementDay evidence.directNotice <;>
    cases hPosting : deemedNotifiedByPosting evidence.posting <;>
    cases hParticipation : evidence.participation <;>
    simp [assessRecipient, hRole, hWritten, hDirect, hPosting, hParticipation]

theorem notice_not_established_iff (announcementDay : Nat) (evidence : RecipientEvidence) :
    (assessRecipient announcementDay evidence).notice = .noticeNotEstablished ↔
      evidence.expressWrittenWaiver = false ∧
        directNoticeEstablished announcementDay evidence.directNotice = false ∧
        deemedNotifiedByPosting evidence.posting = false := by
  cases hWritten : evidence.expressWrittenWaiver <;>
    cases hDirect : directNoticeEstablished announcementDay evidence.directNotice <;>
    cases hPosting : deemedNotifiedByPosting evidence.posting <;>
    simp [assessRecipient, hWritten, hDirect, hPosting]

theorem deemed_waiver_iff (announcementDay : Nat) (evidence : RecipientEvidence) :
    (assessRecipient announcementDay evidence).preemption = .deemedWaived ↔
      evidence.role = .knownPreemptionHolder ∧ evidence.expressWrittenWaiver = false ∧
        (directNoticeEstablished announcementDay evidence.directNotice = true ∨
          deemedNotifiedByPosting evidence.posting = true) ∧
        evidence.participation = .didNotParticipate := by
  cases hRole : evidence.role <;> cases hWritten : evidence.expressWrittenWaiver <;>
    cases hDirect : directNoticeEstablished announcementDay evidence.directNotice <;>
    cases hPosting : deemedNotifiedByPosting evidence.posting <;>
    cases hParticipation : evidence.participation <;>
    simp [assessRecipient, hRole, hWritten, hDirect, hPosting, hParticipation]

theorem party_only_preemption_not_applicable (announcementDay : Nat) (evidence : RecipientEvidence)
    (hRole : evidence.role = .partyOnly) :
    (assessRecipient announcementDay evidence).preemption = .notApplicable := by
  simp [assessRecipient, hRole]

theorem no_deemed_waiver_without_confirmed_nonparticipation
    (announcementDay : Nat) (evidence : RecipientEvidence)
    (hParticipation : evidence.participation ≠ .didNotParticipate) :
    (assessRecipient announcementDay evidence).preemption ≠ .deemedWaived :=
  fun h => hParticipation ((deemed_waiver_iff announcementDay evidence).mp h).2.2.2

theorem no_deemed_waiver_without_notice (announcementDay : Nat) (evidence : RecipientEvidence)
    (hNotice : (assessRecipient announcementDay evidence).notice = .noticeNotEstablished) :
    (assessRecipient announcementDay evidence).preemption ≠ .deemedWaived := by
  obtain ⟨_, hDirect, hPosting⟩ := (notice_not_established_iff announcementDay evidence).mp hNotice
  intro hWaiver
  rcases ((deemed_waiver_iff announcementDay evidence).mp hWaiver).2.2.1 with h | h <;> simp_all

theorem roster_order_independent {Person : Type} (announcementDay : Nat)
    {roster reordered : List (Person × RecipientEvidence)} (hPerm : roster.Perm reordered) :
    (assessRoster announcementDay roster).Perm (assessRoster announcementDay reordered) :=
  hPerm.map _

theorem roster_assessment_iff {Person : Type} (announcementDay : Nat)
    (roster : List (Person × RecipientEvidence)) (person : Person) (assessment : Assessment) :
    (person, assessment) ∈ assessRoster announcementDay roster ↔
      ∃ evidence, (person, evidence) ∈ roster ∧
        assessRecipient announcementDay evidence = assessment := by
  simp only [assessRoster, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_, evidence, hMem, rfl, hAssessment⟩
    exact ⟨evidence, hMem, hAssessment⟩
  · rintro ⟨evidence, hMem, hAssessment⟩
    exact ⟨person, evidence, hMem, rfl, hAssessment⟩

/-- 修改甲的任意证据（包括认定甲已获通知且未参拍）不影响乙的审查记录。 -/
theorem other_recipient_evidence_irrelevant {Person : Type} (announcementDay : Nat)
    (roster : List (Person × RecipientEvidence)) (a b : Person) (hDifferent : a ≠ b)
    (old new : RecipientEvidence) (assessment : Assessment) :
    (b, assessment) ∈ assessRoster announcementDay ((a, old) :: roster) ↔
      (b, assessment) ∈ assessRoster announcementDay ((a, new) :: roster) := by
  simp [assessRoster, Ne.symm hDifferent]

/-! ### 验收例 -/

private def holderWithoutNotice : RecipientEvidence :=
  ⟨.knownPreemptionHolder, false, none, none, .didNotParticipate⟩

private def holderWithDirectNotice : RecipientEvidence :=
  { holderWithoutNotice with directNotice := some ⟨.written, some 10⟩ }

example :
    assessRecipient 13 holderWithDirectNotice = ⟨.directNoticeEstablished, .deemedWaived⟩ ∧
    assessRecipient 12 holderWithDirectNotice = ⟨.noticeNotEstablished, .waiverNotEstablished⟩ := by
  decide

private def holderWithPosting (days : Nat) (reasonDisclosed : Bool) : RecipientEvidence :=
  { holderWithoutNotice with posting := some ⟨true, true, reasonDisclosed, some days⟩ }

example :
    assessRecipient 13 (holderWithPosting 4 true) = ⟨.noticeNotEstablished, .waiverNotEstablished⟩ ∧
    assessRecipient 13 (holderWithPosting 5 true) = ⟨.deemedNotifiedByPosting, .deemedWaived⟩ ∧
    assessRecipient 13 (holderWithPosting 5 false) = ⟨.noticeNotEstablished, .waiverNotEstablished⟩ := by
  decide

example :
    assessRoster 13 [(1, holderWithDirectNotice), (2, holderWithoutNotice)] =
      [(1, ⟨.directNoticeEstablished, .deemedWaived⟩),
        (2, ⟨.noticeNotEstablished, .waiverNotEstablished⟩)] ∧
    (assessRoster 13 [(1, holderWithDirectNotice), (2, holderWithoutNotice)]).Perm
      (assessRoster 13 [(2, holderWithoutNotice), (1, holderWithDirectNotice)]) := by
  exact ⟨by decide, roster_order_independent 13 (List.Perm.swap _ _ _)⟩

example :
    assessRecipient 13 { holderWithDirectNotice with participation := .unknown } =
      ⟨.directNoticeEstablished, .waiverNotEstablished⟩ ∧
    assessRecipient 13 { holderWithoutNotice with expressWrittenWaiver := true } =
      ⟨.excusedByWrittenWaiver, .waivedInWriting⟩ ∧
    assessRecipient 13 { holderWithDirectNotice with role := .partyOnly } =
      ⟨.directNoticeEstablished, .notApplicable⟩ := by
  decide

end CnLaw.Semantics.OnlineAuctionNotice
