## Fine Ceiling for Unlicensed Labor Dispatch

Article 57(2) of the [Labor Contract Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) (2012 amendment effective July 1, 2013) requires a license. Under Article 92(1), the labor authority orders the operator to stop the unlicensed labor dispatch business. The table covers only the monetary terms of the ordinary rule, in fen.

| Established unlawful gains g | Fine | Confiscation of gains |
|---|---|---|
| 0 | Discretionary, up to 5,000,000. No fine is also possible. | None |
| g > 0 | Additional fine from g to 5g inclusive | g, separately |

Articles 6 and 31 of the [Implementing Measures for Labor Dispatch Licensing](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201311/t20131119_781260.html) (MOHRSS Order No. 19, effective July 1, 2013) repeat the licensing requirement and both branches without adding a fixed floor for small positive gains. Resolve Article 34 transitional issues first. Article 20 of the [Interim Provisions on Labor Dispatch](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20240813/t0035_1427021.html) (MOHRSS Order No. 22, effective March 1, 2014) refers to Article 92. Article 24 refers unlawful returns of workers to paragraph 2. The model excludes the per-worker fine for failure to correct by the deadline under paragraph 2.

The caller supplies the scope and gains to [`LaborDispatchFine.assess`](../../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFine.lean). Under Articles 28(2), 32 and 33 of the [Administrative Penalty Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_3712fbfaaed942b3b6b66f14d5288723.html) (2021 revision), the gains calculation, restitution, lighter or mitigated penalties and non-imposition require separate review. Compute only where the ordinary rule applies and no restitution is due. Unresolved scope or unknown gains within scope require review. Out-of-scope cases have a separate result.

`ceiling_lower_iff` proves that the fine ceiling falls below the zero-gain ceiling exactly when `0 < g < 1,000,000`. Gains of one fen and one yuan give ceilings of five fen and five yuan, respectively. At CNY 9,999.99, 10,000 and 10,000.01, the ceilings are CNY 49,999.95, 50,000 and 50,000.05 (`acceptance`). This confirms the ceiling change in [issue #446, item 8](https://github.com/lean-cn-law/lean-cn-law/issues/446). The severity of individual penalties and legislative classification remain for legal review.
