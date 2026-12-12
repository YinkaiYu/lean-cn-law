/-!
# CnLaw.Generated.AdminRegAudit — 国务院行政法规全量静态体检内核证明

镜像锚点：`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` · 基准日：`2026-12-12`
覆盖固定镜像全部 716 个行政法规目录（现行有效扫描 584 部，共 22155 条）。
请勿手工修改；重生成运行 `python scripts/admin_reg_batch_audit.py --mirror <path> --write`。
-/

namespace CnLaw.Generated.AdminRegAudit

def asOfDay : Nat := 20261212
def pinnedMirrorCommit : String := "8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f"
def mirrorDirectoryCount : Nat := 716
def inForceCount : Nat := 584
def amendedCount : Nat := 15
def repealedCount : Nat := 99
def undeterminedCount : Nat := 18
def totalArticlesScanned : Nat := 22155

structure RepealedStatuteEntry where
  shortTitle : String
  repealedOn : Nat
  deriving DecidableEq, Repr

structure RepealedCitationWitness where
  faultId : String
  sourceReg : String
  targetStatute : String
  deriving DecidableEq, Repr

structure DanglingArticleWitness where
  faultId : String
  sourceReg : String
  targetStatute : String
  citedBase : Nat
  targetMaxBase : Nat
  deriving DecidableEq, Repr

structure DanglingParaWitness where
  faultId : String
  sourceReg : String
  targetStatute : String
  targetArt : String
  citedPara : Nat
  actualParas : Nat
  deriving DecidableEq, Repr

structure NumberingGapWitness where
  faultId : String
  regTitle : String
  prevBase : Nat
  nextBase : Nat
  deriving DecidableEq, Repr

structure PunctuationWitness where
  faultId : String
  regTitle : String
  leftCount : Nat
  rightCount : Nat
  deriving DecidableEq, Repr

private theorem list_all_append {α : Type} {p : α → Bool} {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) :
    (xs ++ ys).all p = true := by
  simp [List.all_append, hx, hy]

def repealedRegistry : List RepealedStatuteEntry := [
  ⟨"中外合作经营企业法", 20200101⟩,
  ⟨"中外合资经营企业法", 20200101⟩,
  ⟨"侵权责任法", 20210101⟩,
  ⟨"公路管理条例", 20110701⟩,
  ⟨"农业税条例", 20060101⟩,
  ⟨"劳动教养试行办法", 20131228⟩,
  ⟨"合同法", 20210101⟩,
  ⟨"噪声污染防治法", 20260815⟩,
  ⟨"固体废物污染环境防治法", 20260815⟩,
  ⟨"国家预算管理条例", 19950101⟩,
  ⟨"土壤污染防治法", 20260815⟩,
  ⟨"城市房屋拆迁管理条例", 20110121⟩,
  ⟨"外资企业法", 20200101⟩,
  ⟨"外资金融机构管理条例", 20061211⟩,
  ⟨"大气污染防治法", 20260815⟩,
  ⟨"女职工劳动保护规定", 20120428⟩,
  ⟨"婚姻法", 20210101⟩,
  ⟨"导游人员管理暂行规定", 19991001⟩,
  ⟨"技术合同法", 19991001⟩,
  ⟨"担保法", 20210101⟩,
  ⟨"排污费征收使用管理条例", 20180101⟩,
  ⟨"收养法", 20210101⟩,
  ⟨"放射性污染防治法", 20260815⟩,
  ⟨"期货交易管理暂行条例", 20070415⟩,
  ⟨"民法总则", 20210101⟩,
  ⟨"民法通则", 20210101⟩,
  ⟨"水污染防治法", 20260815⟩,
  ⟨"水路运输管理条例", 20130101⟩,
  ⟨"治安管理处罚条例", 20060301⟩,
  ⟨"测绘成果管理规定", 20060901⟩,
  ⟨"海关法行政处罚实施细则", 20041101⟩,
  ⟨"海洋环境保护法", 20260815⟩,
  ⟨"涉外经济合同法", 19991001⟩,
  ⟨"清洁生产促进法", 20260815⟩,
  ⟨"物权法", 20210101⟩,
  ⟨"环境保护法", 20260815⟩,
  ⟨"环境影响评价法", 20260815⟩,
  ⟨"社会力量办学条例", 20030901⟩,
  ⟨"经济合同法", 19991001⟩,
  ⟨"继承法", 20210101⟩,
  ⟨"耕地占用税暂行条例", 20190901⟩,
  ⟨"船舶吨税暂行条例", 20180701⟩,
  ⟨"营业税暂行条例", 20171119⟩,
  ⟨"行政监察法", 20180320⟩,
  ⟨"车船税暂行条例", 20120101⟩,
  ⟨"车辆购置税暂行条例", 20190701⟩,
  ⟨"道路交通管理条例", 20040501⟩,
  ⟨"铁路运输安全保护条例", 20140101⟩
]

def isRepealedBefore (name : String) (day : Nat) : Bool :=
  repealedRegistry.any (fun r => r.shortTitle == name && r.repealedOn ≤ day)

/-- Mirror accounting conservation: four-state partition sums to 716 directories. -/
theorem catalog_partition_sound :
    inForceCount + amendedCount + repealedCount + undeterminedCount = mirrorDirectoryCount := by decide

/-- Every recorded repealed statute/regulation in the registry took effect on or before `asOfDay`. -/
theorem repealed_registry_dates_valid :
    repealedRegistry.all (fun r => r.repealedOn ≤ asOfDay) = true := by decide

def repealedCitationWitnesses_chunk_0 : List RepealedCitationWitness := [
  ⟨"e97eee6a29cb", "价格管理条例", "治安管理处罚条例"⟩,
  ⟨"cda4fcc43b6e", "公安部对部分刀具实行管制的暂行规定", "治安管理处罚条例"⟩,
  ⟨"d981810274e4", "关于外商参与打捞中国沿海水域沉船沉物管理办法", "合同法"⟩,
  ⟨"6f741d1b8d52", "农民承担费用和劳务管理条例", "治安管理处罚条例"⟩,
  ⟨"0607e46a1238", "医疗废物管理条例", "固体废物污染环境防治法"⟩,
  ⟨"2263ae26f211", "医疗废物管理条例", "固体废物污染环境防治法"⟩,
  ⟨"86d533e06eea", "危险废物经营许可证管理办法", "固体废物污染环境防治法"⟩,
  ⟨"965685facb4a", "危险废物经营许可证管理办法", "固体废物污染环境防治法"⟩,
  ⟨"2564829b109e", "国务院关于外商投资企业和外国企业适用增值税、消费税、营业税等税收暂行条例有关问题的通知", "营业税暂行条例"⟩,
  ⟨"c864051f100c", "国务院关于特大安全事故行政责任追究的规定", "行政监察法"⟩,
  ⟨"8f93c80af64e", "国务院关于禁止在市场经济活动中实行地区封锁的规定", "行政监察法"⟩,
  ⟨"f9fba894ccb4", "学校体育工作条例", "女职工劳动保护规定"⟩,
  ⟨"c420ee7a8785", "安全生产许可证条例", "行政监察法"⟩,
  ⟨"385392c05064", "废弃电器电子产品回收处理管理条例", "固体废物污染环境防治法"⟩,
  ⟨"4cfe9cb4ba87", "废弃电器电子产品回收处理管理条例", "清洁生产促进法"⟩,
  ⟨"4b256acb7d9a", "建设项目环境保护管理条例", "环境影响评价法"⟩,
  ⟨"4abbdb90f209", "排污许可管理条例", "环境保护法"⟩,
  ⟨"583aef23a187", "排污许可管理条例", "环境保护法"⟩,
  ⟨"bc0631115e95", "排污许可管理条例", "环境保护法"⟩,
  ⟨"e1c323bdc1d2", "放射性同位素与射线装置安全和防护条例", "放射性污染防治法"⟩,
  ⟨"57681c28fa4b", "放射性废物安全管理条例", "放射性污染防治法"⟩,
  ⟨"5c033e7dc9b1", "放射性废物安全管理条例", "放射性污染防治法"⟩,
  ⟨"5ecb051e7128", "放射性废物安全管理条例", "放射性污染防治法"⟩,
  ⟨"7b47a6d880bc", "放射性废物安全管理条例", "放射性污染防治法"⟩,
  ⟨"7b8880029dcf", "放射性废物安全管理条例", "放射性污染防治法"⟩,
  ⟨"03e118180e12", "放射性物品运输安全管理条例", "放射性污染防治法"⟩,
  ⟨"323ee1098d6b", "放射性物品运输安全管理条例", "放射性污染防治法"⟩,
  ⟨"b6341d4b1365", "村庄和集镇规划建设管理条例", "治安管理处罚条例"⟩,
  ⟨"46314958ae0c", "海洋倾废管理条例", "海洋环境保护法"⟩,
  ⟨"dbb3c525c57e", "海洋倾废管理条例", "海洋环境保护法"⟩,
  ⟨"08f59dfbae3c", "海洋石油勘探开发环境保护管理条例", "海洋环境保护法"⟩,
  ⟨"10282b4bb636", "海洋石油勘探开发环境保护管理条例", "海洋环境保护法"⟩
]

def repealedCitationWitnesses_chunk_1 : List RepealedCitationWitness := [
  ⟨"1135463d98d6", "海洋石油勘探开发环境保护管理条例", "海洋环境保护法"⟩,
  ⟨"11a87928fb28", "海洋石油勘探开发环境保护管理条例", "海洋环境保护法"⟩,
  ⟨"1eac566ac0df", "海洋石油勘探开发环境保护管理条例", "海洋环境保护法"⟩,
  ⟨"26a0c1b6c33a", "海洋石油勘探开发环境保护管理条例", "环境保护法"⟩,
  ⟨"625057ab56c1", "海洋石油勘探开发环境保护管理条例", "海洋环境保护法"⟩,
  ⟨"d9abc551d10f", "海洋石油勘探开发环境保护管理条例", "海洋环境保护法"⟩,
  ⟨"e1061474a028", "海洋石油勘探开发环境保护管理条例", "海洋环境保护法"⟩,
  ⟨"9488aaced139", "渔业法实施细则", "治安管理处罚条例"⟩,
  ⟨"3606826bc028", "畜禽规模养殖污染防治条例", "水污染防治法"⟩,
  ⟨"9563329a9f78", "畜禽规模养殖污染防治条例", "固体废物污染环境防治法"⟩,
  ⟨"40aec7e5d5ca", "规划环境影响评价条例", "环境影响评价法"⟩,
  ⟨"cfeb3b171650", "规划环境影响评价条例", "环境影响评价法"⟩,
  ⟨"fce710d04958", "计算机软件保护条例", "继承法"⟩,
  ⟨"163fa554550c", "财政违法行为处罚处分条例", "担保法"⟩,
  ⟨"3586a6b2191c", "财政违法行为处罚处分条例", "行政监察法"⟩,
  ⟨"3be744a2f66a", "财政违法行为处罚处分条例", "行政监察法"⟩,
  ⟨"243bbe5287ee", "邮政法实施细则", "治安管理处罚条例"⟩,
  ⟨"b6862f1f19e9", "邮政法实施细则", "治安管理处罚条例"⟩,
  ⟨"876875f0b3fa", "防止拆船污染环境管理条例", "海洋环境保护法"⟩,
  ⟨"ee5b75f94b41", "防止拆船污染环境管理条例", "环境保护法"⟩,
  ⟨"f7b65eef2505", "防止拆船污染环境管理条例", "水污染防治法"⟩,
  ⟨"765f30424ec7", "防治海洋工程建设项目污染损害海洋环境管理条例", "海洋环境保护法"⟩,
  ⟨"29ecea20af1a", "防治船舶污染海洋环境管理条例", "海洋环境保护法"⟩,
  ⟨"2b0d07bf0835", "防治船舶污染海洋环境管理条例", "海洋环境保护法"⟩,
  ⟨"3209f41deb98", "防治船舶污染海洋环境管理条例", "海洋环境保护法"⟩
]

def repealedCitationWitnesses : List RepealedCitationWitness := repealedCitationWitnesses_chunk_0 ++ (repealedCitationWitnesses_chunk_1)

/-- Every proved repealed-statute citation targets a norm repealed on or before `asOfDay`. -/
theorem all_repealed_citations_verified :
    repealedCitationWitnesses.all (fun w => isRepealedBefore w.targetStatute asOfDay) = true := by
  unfold repealedCitationWitnesses
  have h0 : (repealedCitationWitnesses_chunk_0).all (fun w => isRepealedBefore w.targetStatute asOfDay) = true := by decide
  have h1 : (repealedCitationWitnesses_chunk_1).all (fun w => isRepealedBefore w.targetStatute asOfDay) = true := by decide
  exact list_all_append h0 (h1)

def danglingOutOfRangeWitnesses : List DanglingArticleWitness := [
]

/-- Every proved out-of-range dangling citation exceeds the target statute/regulation maximum article. -/
theorem all_dangling_out_of_range_verified :
    danglingOutOfRangeWitnesses.all (fun w => w.targetMaxBase < w.citedBase) = true := by decide

def danglingParaWitnesses : List DanglingParaWitness := [
  ⟨"1f0739819220", "地方志工作条例", "著作权法", "16", 2, 1⟩
]

/-- Every proved out-of-range paragraph citation exceeds the target article's actual paragraph count. -/
theorem all_dangling_para_verified :
    danglingParaWitnesses.all (fun w => w.actualParas < w.citedPara) = true := by decide

def numberingGapWitnesses : List NumberingGapWitness := [
]

/-- Every proved numbering gap skips at least one integer article number. -/
theorem all_numbering_gaps_verified :
    numberingGapWitnesses.all (fun w => w.prevBase + 1 < w.nextBase) = true := by decide

def punctuationWitnesses : List PunctuationWitness := [
]

/-- Every proved delimiter imbalance has strictly unequal opening and closing counts. -/
theorem all_punctuation_imbalances_verified :
    punctuationWitnesses.all (fun w => w.leftCount != w.rightCount) = true := by decide

end CnLaw.Generated.AdminRegAudit
