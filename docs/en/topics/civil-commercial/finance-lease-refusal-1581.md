---

### Civil Code Article 740: two refusal grounds and a separate notice duty

The [rule model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/FinanceLeaseRefusal.lean) addresses [issue #1581](https://github.com/lean-cn-law/lean-cn-law/issues/1581). It checks Article 740 of the Civil Code effective on 1 January 2021 against the [official text](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) and `corpus/civil_code_contracts.md`, lines 987–993. The financing lease relationship and applicable edition must already have been established externally. This is positive rule verification; no legislative defect or amendment is registered.

The seller's breach of its delivery obligation to the lessee is a shared prerequisite. The first ground is **serious nonconformity with the agreement** and requires no demand. The second requires failure to deliver as agreed and continued non-delivery within the assessed reasonable period after an effective demand by either the lessee or the lessor. Each actor alone can satisfy the demand requirement. Each demand is paired with its own deadline; an actor's demand cannot be combined with the other's deadline. `art740_right_iff` states the complete necessary and sufficient conditions. Constructive witnesses and separate actor examples establish that the quantified premises are inhabited.

Times are integer positions on one common timeline. The reasonable deadline, including calendar adjustments, is assessed externally. With demand at 10 and deadline at 20, queries at 19 and 20 do not establish expiration; continued non-delivery at 21 does. Actual delivery at 20 defeats the second ground, whereas delivery at 21 preserves the historical failure within the earlier window. The model does not assess subsequent acceptance, waiver or other later effects. Dispatch, a proposed delivery and a logistics forecast are not actual delivery. `known none` means verified non-delivery through the query time; missing evidence must use `missing`. Relevant contradictory records, including an actual delivery dated after the query or a deadline no later than its demand, return `conflict`.

**Notice after actual refusal is evaluated separately.** `noticeDuty` depends only on actual refusal. `noticeCompliance` separately checks notice to the lessor and its timeliness. Where notice has not yet been given, the duty is triggered but its violation requires a separate external finding that the opportunity for timely notice has expired. If that opportunity remains open, the result is pending; missing evidence, conflicts and pending assessment stay distinct. Giving notice cannot create a refusal right. Without actual refusal, this notice duty has not been triggered. Missing or conflicting notice evidence does not contaminate the refusal assessment; a rejected or unresolved refusal ground does not erase the notice duty triggered by verified actual refusal.

| Acceptance scenario | Refusal qualification | Notice result, assuming verified actual refusal |
|---|---|---|
| Delivery breach and serious nonconformity, no demand | Established | Evaluated independently |
| Breach, non-delivery as agreed, lessee demand alone and expired uncured period | Established | Evaluated independently |
| Same facts with a lessor demand alone | Established | Evaluated independently |
| Delivery breach affirmatively refuted, other fields unchanged | Not established under this article | Notice duty still triggered |
| No demand, unexpired window or delivery within the window, with the first ground also refuted | Not established under this article | Evaluated independently |
| Delivery evidence missing / conflicting / reasonable deadline awaiting assessment | Second ground preserves the corresponding unresolved status | Evaluated independently |
| Refusal ground established, notice not yet given and opportunity still open | Established | Pending |
| Refusal ground established, notice absent after opportunity expired, or an actual notice assessed as late | Established | Violated |
| Notice absent and expiration evidence missing / conflicting / awaiting assessment | Assessed independently | Corresponding unresolved status |

Seriousness, demand effectiveness, the reasonable deadline, timeliness and expiration of the opportunity for timely notice remain external determinations; `reserved` does not authorize an invented fixed period. Separate outputs retain both statutory grounds and both demand windows. One established sufficient ground supports the summary while the other ground's unresolved status remains visible. `refuted` concerns only the relevant Article 740 ground, not all possible legal rights. The article does not calculate money or automatically determine termination, rent suspension or damages.
