<p><img src="site/assets/logo.svg" height="40" alt="LEAN-CHINA-LAW 谕示裁定枢机"></p>

# 中国法律体系形式化建模与立法验证

[**在线阅读门户**](https://www.yykspace.com/lean-cn-law/) | [**认识 Lean（原理导读）**](https://www.yykspace.com/lean-cn-law/docs/about-lean.html) | [**第一期公众报告**](https://www.yykspace.com/lean-cn-law/public/phase-1.html) | [**第一期研究报告**](https://www.yykspace.com/lean-cn-law/research/phase-1.html) | [**第二期研究报告**](https://www.yykspace.com/lean-cn-law/research/phase-2.html) | [**演进路线图**](https://www.yykspace.com/lean-cn-law/docs/roadmap.html) | [**English**](README_EN.md)

[![CI](https://img.shields.io/github/actions/workflow/status/YinkaiYu/lean-cn-law/ci.yml?branch=main&label=CI)](https://github.com/YinkaiYu/lean-cn-law/actions/workflows/ci.yml)
[![Pages](https://img.shields.io/github/actions/workflow/status/YinkaiYu/lean-cn-law/pages.yml?branch=main&label=Pages)](https://www.yykspace.com/lean-cn-law/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-181830.svg)](lean-toolchain)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-1854C0.svg)](LICENSE)

LEAN-CHINA-LAW 是**中国首个面向成文法体系的开源 Lean 4 形式化与机器验证项目**，旨在逐步为现行法律、行政法规与司法解释建立可机检的逻辑与数学模型，在法律适用与修订前发现隐蔽的计算断崖、条文盲区与逻辑冲突，并检验修法草案的完备性。

目前已完成第一期试点（v0.1），覆盖《劳动合同法》《个人所得税法》《中华人民共和国民法典（继承编）》及配套行政法规、司法解释共 **6 部权威文本、284 条**；长期全法典扩展路线见 [`docs/ROADMAP.md`](docs/ROADMAP.md)。

第二阶段（v0.2 进行中）已陆续合入现行《企业破产法》（136 条）、[劳动与人事争议相关六份司法解释](docs/labor-judicial-interpretations.md)、[26 件民法典配套及相关司法解释](docs/civil-judicial-interpretations.md)、《劳动合同法》第20条试用期工资底线增补、2023 修订《公司法》（266 条）、2023 修正本《刑法》第一编总则（103 个官方条号含增设的第 17 条之一与第 37 条之一）与第 69 条数罪并罚区间核验、部分废止条款按日期引用时间窗核验，以及[《民法典》合同编](corpus/civil_code_contracts.md)（526 条）、第 586—588 条定金规则及第 560—561 条普通还款抵充核验，[物权编](corpus/civil_code_property.md)（258 条）和第278条业主共同决定表决门槛核验，以及[人格权编](corpus/civil_code_personality.md)（51 条）、[婚姻家庭编](corpus/civil_code_family.md)（79 条）与[侵权责任编](corpus/civil_code_tort.md)（95 条）骨架结构核验；全库现累计覆盖 **46 部官方规范文本、2,647 条编号条文 + 1 份无条号批复、737 处体内有效互引 + 1 处历史废止定位、69 个 `.lean` 文件、424 条公开定理与 22 项登记发现**（详见[第二期研究报告](https://www.yykspace.com/lean-cn-law/research/phase-2.html)）。

---

## 一、什么是 Lean 与法律形式化？为什么这件事至关重要？

- **什么是 Lean 4**：Lean 4 是数学与计算机科学前沿的**交互式定理证明器**（2026 年底，数学家 Levent Alpöge 与 Claude 基于 Lean 4 给出了约 1,700 万行、数日内即获社区机器验真的**黎曼猜想与广义黎曼猜想**完整形式化证明，并进一步推进 **abc 猜想**等数论难题的形式化）。普通软件测试只能检查抽样样例，大语言模型则存在概率幻觉；而 Lean 内核能从底层公理出发，一次性证明一条规则对**无穷多种输入永远成立**，或将藏在极窄临界缝隙（如“月薪多 1 元”）中的反例精准逼出。
- **什么是法律形式化与边界克制**：将官方成文法中的刚性算式、门槛、顺位与引用关系转译为精确的类型与函数，同时恪守法学“开放纹理（Open Texture）”边界——凡“情节严重”“合理期限”等需要法官衡平裁量的条文，显式标记为保留区，绝不让机器越界替代人工裁量。
- **LEAN-CHINA-LAW 的四层零信任架构**：① **权威语料防篡改层**（逐字收录国家法律法规数据库等官方原文 + SHA-256 指纹锁定）→ ② **规范骨架层**（内核证明全库编号连续与体内交叉引用全部有效：第一期基线 284 条 / 90 处互引，全库累计已达 2,647 条 + 1 份批复 / 737 处体内有效互引）→ ③ **精确算术语义层**（禁用浮点数，纯整数“分”/“月”与精确分数 `Frac` 建模，同时证明漏洞反例、正面守恒律与修法草案补丁）→ ④ **零依赖公理审计层**（纯 Lean 4.36.0、零 Mathlib、零 `sorry`/自定义公理，第一期 91 条基线及全库 424 条公开定理全部通过 `#print axioms` 审计）。
- **为什么是今天（大模型 × Lean 4 的历史窗口）**：大语言模型打破了过去三百年手工形式化法典的人力瓶颈，Lean 4 内核则以 100% 确定性消灭大模型幻觉。两者结合，首次让“为中国成文法体系建立立法事前风洞与可信法律 AI 确定性底座”成为可落地的开源基础设施。完整原理与三组交互演示详见 [**《认识 Lean：原理、架构与前景》**](https://www.yykspace.com/lean-cn-law/docs/about-lean.html)。

---

## 二、第一期试点核心发现（6 部官方文本 / 284 条）

作为全法律体系工程的第一期试点，我们逐字收录并核对了上述 **6 部权威法律、行政法规与司法解释**（共 **284 条、410 款、199 项**），用计算机数学证明器（Lean 4）对全部 **90 处**体内交叉引用做了有效性检验，同时将 **85 条**包含“合理期限”“情节严重”“可以酌情”等字样的条文诚实标记为**需要法官结合生活情理作判断的弹性条款**，不强行替代人工裁量。

为了防止把立法者有意保留的弹性设计误报为“漏洞”，我们对核验出的 **11 项重点发现**作了严格甄别：**5 项立法技术瑕疵**、**3 项待明确补充的规范空白**、**3 项立法刻意设定的阶梯与不对称规则**：

| 序号 | 涉及法规与条文 | 性质甄别 | 通俗算例或生活矛盾 | 修法或解释建议与验证结论 |
|---:|---|---|---|---|
| **1** | **《劳动合同法》第47条第2款** | 立法技术瑕疵 | 20年工龄、当地社平工资 1 万元：月薪 **30,000 元**合法补偿 **60 万元**（违法辞退双倍赔 120 万）；月薪 **30,001 元**骤降至 **36 万元**（双倍赔 72 万）。**多赚 1 元反亏 24 万（双倍少拿 48 万）** | 给出两种通过数学检验的平稳方案：解除 12 年限制，或改为不与月薪挂钩的 36 倍统一总额封顶，彻底消灭断崖 |
| **2** | **个税年终奖单独计税政策**（财税〔2018〕164号 & 2023年第30号公告） | 立法技术瑕疵 | 用“年终奖 ÷ 12”查税率却只减 **1 个月** 速算扣除数：在 3.6万、14.4万、30万、42万、66万、96万元 6 个节点**多发 1 元税后反亏 2,309.10 元至 87,999.45 元** | 对比 2027 年底到期后并入综合所得（已证本身完全无断崖）与改采年度速算扣除数两种路径 |
| **3** | **《民法典》第1121条第2款（两人盲区）** | 立法技术瑕疵 | “推定没有其他继承人的人先死亡。都有其他继承人……”——若一对孤寡老夫妻**双方均无其他继承人**且同时遇难，后句漏掉，照搬前句会互相推出对方先死 | 改用涵盖多人的清晰措辞补齐“均无其他继承人”情形，并对比“同时死亡”与“按辈份推定”两案 |
| **4** | **《民法典》第1121条第2款（三人非传递）** | 司法解释空白 | 三人以上遇难（如丈夫—妻子—岳母），“相互有继承关系”不会自动传递（丈夫与岳母通常无直接互继关系），局部推定如何拼成全局顺位缺少细则 | 建议最高法司法解释补充多人局部顺位协调规则 |
| **5** | **《民法典》第1142条第3款**（配合第1134–1137条） | 立法技术瑕疵 | 遗嘱只需写明“**年、月、日**”，同一天立两份内容冲突且无法判别先后的有效遗嘱，“以最后的遗嘱为准”无唯一解 | 穷尽时序证据仍无法判定时，冲突部分依第1154条按法定继承办理，严禁变相复活公证遗嘱特权，且不复活已撤回旧遗嘱 |
| **6** | **《劳动合同法》第14条第2款第(三)项** | 司法解释空白 | 连续两次固定期限合同到期后“续订劳动合同的”长期分裂为北京（员工提出即必签无固定期限）与上海传统（需双方合意）两大口径 | 建议修法删除句末歧义字眼或写明协商一致，衔接《实施条例》第11条与 2025 年司法解释（二） |
| **7** | **《劳动合同法实施条例》第20条 vs 第47条第3款** | 立法技术瑕疵 | 解除合同时“代通知金”按上一个月工资，“经济补偿”按前 12 个月均薪，浮动奖金人群两笔钱基数打架 | 建议直接引致第 47 条第 3 款及条例第 27 条，并保护医疗期病假低薪等特殊人群 |
| **8** | **《个税法》第6条第1款第(一)项 vs 年终奖单独计税** | 征管细则空白 | 年薪 5 万、专项附加等扣除 8.4 万、年终奖 3 万：选“单独计税”白白浪费免税额度多交 **900 元**，选“合并计税”只需 **0 元** | 建议汇算系统默认预填较低税额并显著提示纳税人核对确认 |
| **9–11** | 《劳动合同法》第19条（35 vs 36月试用期跳三倍）、《民法典》第1124条（遗产处理前 vs 60日沉默后果相反）、第1128条（直系无限代位 vs 旁系只到侄甥） | 有意留白 / 制度阶梯与不对称设计 | 虽非计算漏洞，却是普通家庭与职场最常踩中的暗礁（例如非继承人的保姆/朋友不知 60 天期限而失去遗赠） | 已在白皮书与修法对照表中附实务避坑提醒与告知责任建议 |

> 同样经过严格证明的**正面结论**：在现行法没有问题的地方，我们也用数学证明了现行《个人所得税法》综合所得常规税率表**自身完全没有断崖**，且《民法典》继承编按第 1130 条第 1 款一般均等分配基准时，**无论家谱多深、多少代孙辈或胎儿预留，所有人分得份额之和永远恰好等于 100%**（法条与验证细节见 [`docs/legal-mapping.md`](docs/legal-mapping.md)）。

---

## 三、从入门到深入：在线阅读导览

- **在线阅读门户**：[**https://www.yykspace.com/lean-cn-law/**](https://www.yykspace.com/lean-cn-law/)（支持中英双语切换及电脑、手机端阅读）
- **零基础入门**：[认识 Lean：什么是 Lean、法律形式化原理与系统架构](https://www.yykspace.com/lean-cn-law/docs/about-lean.html)
- **公众报告系列**（面向广泛读者，通俗直观、图文并茂、多举生活算例）：
  - [第一期公众报告：《当数学证明走进成文法：三部民生法律的边界检视》](https://www.yykspace.com/lean-cn-law/public/phase-1.html)
- **研究报告系列**（面向法学、立法与司法实务界，完整呈现形式化验证、修法建议草案对照与法条声明映射）：
  - [第一期研究报告：《劳动合同法、个人所得税法与民法典继承编的形式化验证与立法建议》](https://www.yykspace.com/lean-cn-law/research/phase-1.html)（含[白皮书原稿](docs/findings-for-public.md)、[修法草案对照表](docs/amendment-proposals.md)、[法条映射索引](docs/legal-mapping.md)）
  - [第二期研究报告（v0.2 进行中）：《企业破产法、公司法、刑法总则与司法解释形式化验证》](https://www.yykspace.com/lean-cn-law/research/phase-2.html)（涵盖现行《企业破产法》、2023 修订《公司法》、《刑法》总则、6 份劳动司法解释、26 件民事司法解释、《劳动合同法》第20条增补及《民法典》人格权、婚姻家庭、侵权责任三编骨架核验）
- **演进规划与复核档案**：
  - [演进路线图](https://www.yykspace.com/lean-cn-law/docs/roadmap.html)（[Markdown 原稿](docs/ROADMAP.md)）
  - [多轮独立复核与收敛记录](https://www.yykspace.com/lean-cn-law/docs/audit-log.html)（[Markdown 原稿](docs/audit-log.md)）
  - [参与共建与线索提交指南](https://www.yykspace.com/lean-cn-law/docs/contributing.html)（[Markdown 原稿](CONTRIBUTING.md)）

---

## 四、参与共建

欢迎法学研究者、立法工作者、实务律师、财税与人力从业者，以及关注法律细节的读者通过以下方式参与：

### 方式一：提交线索与法学复核意见
- **发现法条漏洞或算例冲突**：使用[「法律漏洞线索模板」](https://github.com/YinkaiYu/lean-cn-law/issues/new?template=legal-loophole.md)，写下涉及的法条、具体数字例子与修改建议即可（如涉及真实案件，请先匿名脱敏）。
- **对现有结论做“法学把关”**：如果某个问题已有最新司法解释回应，或属于立法有意留白，欢迎通过[「法条忠实性复核模板」](https://github.com/YinkaiYu/lean-cn-law/issues/new?template=legal-review.md)指正。
- **推荐下一部纳入核验的法律**：通过[「新增法规提名模板」](https://github.com/YinkaiYu/lean-cn-law/issues/new?template=new-statute.md)提名下一批法规。

### 方式二：借助 AI 助手参与补充
把下方括号里的内容换成您的想法，直接发给您的 AI 助手（如千问办公、Workbuddy、豆包、DeepSeek Harness、Claude Code 等）即可：

```text
请帮我向开源项目 https://github.com/YinkaiYu/lean-cn-law 贡献以下内容：【填写想补充的法律法规、漏洞线索或修改意见】。请先拉取仓库并阅读其中的 AGENTS.md，按规范完成修改、核验并帮我提交贡献（PR）。
```

---

## 五、与其他开源项目的关系

- **[`lexifina/china-law`](https://github.com/lexifina/china-law)**：高质量保存了中国法律法规的历史修订版本，但其漏洞检测目录至今标注“尚未运行”。
- **[`lexifina/lean-us-law`](https://github.com/lexifina/lean-us-law)**：聚焦美国联邦法律体系的 Lean 4 形式化与漏洞分析。
- **[`laubeing-droid/legal-math-modeling`](https://github.com/laubeing-droid/legal-math-modeling)**：侧重基于 Mathlib 的抽象法理数学理论与律师办案 AI 工具栈。
- **本项目（LEAN-CHINA-LAW）**：聚焦**轻量纯 Lean 4（零 Mathlib）的现行中国成文法逐字原文核验、具体漏洞证明、修法草案事前验证与面向公众和立法界的双轨报告**，并在底层数据格式上兼容 `china-law` 生态，便于向《民法典》全编、《公司法》《破产法》《刑法》持续扩展。

---

## 六、贡献者、版权协议与免责声明

本项目由开源社区平等共建，衷心感谢每一位参与形式化建模、法学复核、问题反馈与法规清单核对的贡献者（以下按 GitHub 用户名顺序自动同步，完整动态名单见 [GitHub Contributors](https://github.com/YinkaiYu/lean-cn-law/graphs/contributors)）：

<!-- contributors:start -->
<table>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/alan-yahya">
        <img src="https://avatars.githubusercontent.com/u/67372285?v=4&amp;s=96" width="64" height="64" alt="alan-yahya" /><br />
        <sub><b>@alan-yahya</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/asecond001">
        <img src="https://avatars.githubusercontent.com/u/45568874?v=4&amp;s=96" width="64" height="64" alt="asecond001" /><br />
        <sub><b>@asecond001</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/congwen-dotcom">
        <img src="https://avatars.githubusercontent.com/u/319395646?v=4&amp;s=96" width="64" height="64" alt="congwen-dotcom" /><br />
        <sub><b>@congwen-dotcom</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/crazywoola">
        <img src="https://avatars.githubusercontent.com/u/100913391?v=4&amp;s=96" width="64" height="64" alt="crazywoola" /><br />
        <sub><b>@crazywoola</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/LianghongMo">
        <img src="https://avatars.githubusercontent.com/u/119024240?v=4&amp;s=96" width="64" height="64" alt="LianghongMo" /><br />
        <sub><b>@LianghongMo</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/maix00">
        <img src="https://avatars.githubusercontent.com/u/59402841?v=4&amp;s=96" width="64" height="64" alt="maix00" /><br />
        <sub><b>@maix00</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/messyqokee">
        <img src="https://avatars.githubusercontent.com/u/59786486?v=4&amp;s=96" width="64" height="64" alt="messyqokee" /><br />
        <sub><b>@messyqokee</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/picasso250">
        <img src="https://avatars.githubusercontent.com/u/1884104?v=4&amp;s=96" width="64" height="64" alt="picasso250" /><br />
        <sub><b>@picasso250</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/weartem13">
        <img src="https://avatars.githubusercontent.com/u/146886523?v=4&amp;s=96" width="64" height="64" alt="weartem13" /><br />
        <sub><b>@weartem13</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/WenjieChenfromChina">
        <img src="https://avatars.githubusercontent.com/u/159882841?v=4&amp;s=96" width="64" height="64" alt="WenjieChenfromChina" /><br />
        <sub><b>@WenjieChenfromChina</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/YinkaiYu">
        <img src="https://avatars.githubusercontent.com/u/104674783?v=4&amp;s=96" width="64" height="64" alt="YinkaiYu" /><br />
        <sub><b>@YinkaiYu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Zhen1999">
        <img src="https://avatars.githubusercontent.com/u/64884652?v=4&amp;s=96" width="64" height="64" alt="Zhen1999" /><br />
        <sub><b>@Zhen1999</b></sub>
      </a>
    </td>
  </tr>
</table>
<!-- contributors:end -->

- **开源协议**：本项目代码、验证模型与研究文档采用 **Apache License 2.0**（详见 [`LICENSE`](LICENSE)）；`corpus/` 目录内收录的中国法律法规与司法解释原文依据《中华人民共和国著作权法》第五条第（一）项属于公有领域文件（详见 [`NOTICE`](NOTICE)）。
- **免责声明**：本项目全部内容仅用于立法技术研究、法学教育交流与公共讨论，**不构成任何具体案件、劳动争议、遗产分配或税务申报的正式法律意见、律师建议、税务筹划方案或司法裁判依据**。现实个案请结合全部证据材料、最新有效规定与专业律师、税务师意见处理。
