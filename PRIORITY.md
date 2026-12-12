# 逐项查新与贡献边界

核对日期为 2026 年 12 月 13 日，北京时间。先查母问题的公开表述，确定精确定理后再以矩阵、着色、整数分拆和形式化等不同语言比对。下列日期采用报告署期、预印本初稿或可核对的公开版本。没有把代码库的创建日期当作独立优先权证明。

## 1　问题来自哪里

[Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 的初稿于 2019-03-11 提交，研究 Gallai 着色的逐色分布，已有降序前缀质量限制和一般存在性。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 于 2019-10-30 提交改进界。这里的配额是带编号的边数，允许零配额。

[Jun Yan 的 Warwick 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31) 封面署 2023-05-19，前部从连通图叙述。第 31 页列出所有退化度二图的增长阶问题，也问临界起点以下哪些配额可行。报告日期不能确定文件首次上线时间。

[Wu、Yan，2023-09-11，原文第 1–2 页](https://arxiv.org/pdf/2309.05606#page=2) 对一般简单图给出定义 1.3 与问题 1.5。对固定 $H$ 和正整数 $k$，取最小起点，使每个更大或相等的 $n$ 及每个总和为 $\binom n2$ 的有序非负整数向量，都存在精确实现且无全局边色互异的 $H$ 子图。不要求诱导。若无起点则为无穷。定理 1.2 给三角形阶，定理 1.7–1.9 处理森林、高退化度和退化度二的一般范围。母题至今在本研究中只得到部分推进。

本文研究的列种数、允许漏边的覆盖和固定线性阶上的最少列种数是为分析构造能力提出的辅助问题。未找到 2023 年原文已经逐字提出它们的证据。这些问题沿用固定配额、可自适应选择实现、最小最终起点的量词。[Theorem A](PAPER.md) 直接刻画结构性质的阈值。[图目标接口](Rainbow/Transfer.lean)只给原问题的一侧充分条件。

## 2　相同参数下最接近的公开工作

以下同账号研究均为直接的已知背景，链接固定到核对版本。它们不能代替第三方评议。

| 公开工作 | 已有内容和本次的分界 |
|---|---|
| [圈及伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) | 含环伪森林达到三角形阶。其切团、质量、路径和星形工具是本文上游。零列情形已有同阶结论。 |
| [蝴蝶图](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)、[所有固定风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c) | 已用大小色预算、局部表和分层收费。共点三角形可以有三角形阶。统计小色质量并非本文独有。 |
| [退化度二划分](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c)、[极小障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7) | 两片诱导森林和单侧跨度上限二的失败给线性界，最小失败者有九点。本文要求跨邻域同时可强染色，控制整个宿主的列；没有把跨度界当成充要条件。 |
| [书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)、[宝石图](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e) | 多页书及五点路径平方的 $k^{4/3}$ 阶，已有组号、点对限制及调色板界。目标是副本所能使用的结构。 |
| [仙人掌和双环](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233) | 已有单组相同列和两部无彩虹环，给七点链 $O(k^{4/3})$。 |
| [有序划分与分离](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae)、[全邻点障碍](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81) | 基本划分与强化有序划分的逆向推断均有反例。即使满足后者也可能是线性阶。已知某些线性构造可用逐行不同的切点，它们不要求全局共同的列类别。 |
| [共点书图](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05)、[非相邻端点的二步路](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501) | 已有局部稠密条件、共点粘合、三条与四条路径的不同阶。本文没有重算这些阶。 |
| [七点三角形链](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0) | 最直接上游。其 [Reserve](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/Reserve.lean) 给单组 $ku$ 启动和 $Nu$ 收尾，其 [TwoPalettes](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/TwoPalettes.lean) 用两种小配额强迫可扩张结构。严格单组情形无须本文新方法，旧构造给上界且所有单组模板都避开彩虹七点链，旧下界即可使用。旧证明不要求多组都必须出现指定大小，更没有量化任意跨边覆盖。 |
| [完全均衡局部书图](https://github.com/QingCaiA/balanced-rainbow-books/tree/3b2e65e496abbeb6fe98450160615b8290c0079c)、[短路径容量](https://github.com/QingCaiA/rainbow-short-paths/tree/5c91f6319f5fa8799efec52144fe3c017304b102) | 前者对每个顶点和颜色规定局部度，含候选中间点删除界。后者给彩虹子图短路径共同位置界及若干一重细分的 $k^{4/3}$ 阶。两者均与本题的全局列种数及允许跨行重叠的覆盖不同。 |
| [一般 2-树的新尺度](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e) | 已有无全邻点的线性判据和部分锥图的 $k^{5/4}$ 阶。本文两种列的量级含额外因子 $(\ln k)^{-1/4}$，参数针对宿主分解。两个结论不能互作图阈值的下界。 |

## 3　分项比较

**上界。** [Wu–Yan 第 4 节](https://arxiv.org/pdf/2309.05606#page=9) 的逐层切分、从大颜色支付和保留小团已经产生对数。前述单组方案已经使用合并容量。本文 [universal_plan](Rainbow/Stack.lean#L51) 把附加对象放宽为任意可吸收配额的集合，逐层累计整行支付后再用星切分给第二部内部着色。后一个步骤使最大组宽超出单色团可负担的情形也能运行。若直接要求每个新组都独自达到初始预留条件，会丢掉逐层增加的可用量。

**下界。** [Wu–Yan 第 13–15 页](https://arxiv.org/pdf/2309.05606#page=13) 和上游仙人掌工作已有分档配额和调和和。本文的无彩虹三角形内部估计直接改编自公开的 [cheap_end](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/Rainbow/PeelEnds.lean)，不单独据此主张方法首创。新组合是用一个配额向量同时给 $p+1$ 个不交宽度区间留下正的必付体积，覆盖在看到向量和染色以后才选，且允许额外损失。区间收费本身只需一个覆盖和调色板上限。

**线性阶。** 若把固定 $p$ 的阶式直接反解为 $p$ 的下界，会忽略常数和起效点都依赖 $p$。本文 [price](Rainbow/Price.lean) 先对一个染色取得一套短和集，再同时测量所有调色板，与等距配额组配合，得到线性阶上的对数必要性。有限重集的计数和平均法都是基础工具。重叠覆盖不再给逐色精确加法，本文没有把这一步外推给放宽版。

**整数分配。** [Reid Hardison，2019-08-21 提问，Ilya Bogdanov，2019-11-13 回答并于次日修订](https://mathoverflow.net/questions/338888/dividing-a-chocolate-bar-into-any-proportions/345971#345971) 已有固定分拆服务任意需求、前缀检验、最大块优先和几何递推。其第一步把前缀阈值 $s$ 限制在 $(k-1)s\le L$。支出为 $t$ 时若 $(k-1)(t-1)>L$，论证不能直接引用这个截断假设。本文 [boundary](Supplement/Boundary.lean) 给出每个 $k\ge5$ 的失败族，[exact_cost](Rainbow/Coins.lean#L48) 在每个实际出现的支付额处测试，并在必要性证明中允许前 $k-1$ 份需求不等。只针对显示的判据，不就该回答的最优分拆算法下结论。判据和贪心方法的思想有明确先例。

**相邻术语。** [Eckstein 等，2021-04-07，第 16 页定义 2](https://arxiv.org/pdf/2104.03138#page=16) 按全图的逐色邻域区分顶点，研究删边消除诱导多色路或圈。本文只限制切口上一侧的列类型，且给定的是颜色总重数。[Lang、Stein，2015-01-22](https://arxiv.org/abs/1501.05619) 对二部图两侧规定逐点颜色个数，研究单色分拆。[Trygub，2023-04-28](https://arxiv.org/abs/2304.14579) 刻画 Gallai 完全图逐点颜色度序列。[Falgas-Ravry、Markström、Räty，2024-04-29 期刊在线版](https://link.springer.com/article/10.1007/s00493-024-00102-6) 的 Gallai colouring templates 是同顶点集上的三个图，主要对象是密度三元组。它允许同一条边属于多个图。本文每条边只取一个标签。[Agnarsson、Halldórsson 的强染色](https://math.gmu.edu/~geir/33510248.pdf) 解释了跨邻域内标签互异的标准术语，本文不把冲突图转换本身当作新理论。

## 4　检索与形式化

按题名、两位作者、2309.05606 和引文线索查找，并组合检索 Gallai colouring、color distribution sequence、rainbow H-free、prescribed multiplicities、colour counts、G-sequences、monochromatic rows、distinct columns、colored neighborhood diversity、strong coloring、anti-Ramsey、universal partition、complete partition、refinement、integer payments、中文逐色配额和边数等。对整数分配的等价说法检出了上述早期答案。Crossref 题名检索前五条未直接匹配。[OpenAlex 已收录原稿](https://openalex.org/W4386655748)，被引清单请求和 Semantic Scholar 请求均返回 429。没有据此认定零引用。

核对了 [Google DeepMind 的公开形式化](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)，包括 [Defs](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean) 的 `rainbowColorThreshold` 和 [DegeneracyTwo](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean) 的 `degen2_threshold_upper`、`degen2_finite`、`degen2_isBigO`。没有引入该项目源码。

GitHub 的语言筛选未命中已知样本，改用文件扩展名复查。`rainbowColorThreshold extension:lean`、`"2309.05606" extension:lean`、`"rainbow" "Gallai" "quota" extension:lean` 分别返回 5、6、1 项，均指向上述仓库。`"rainbow" "colour distribution sequence" extension:tex` 和 `"m-universal partition" extension:lean` 未命中。近期公开仓库可能尚未被索引，另对本账号直接查仓库和固定提交。未公开资料不作为本文证据。

本次没有检出更早覆盖固定列种数的全族双侧界、放宽端点分离、线性阶所需列数的匹配下界或同一组 Lean 主声明的公开证明。检索不覆盖全部语种、未索引讲义、学位论文、其他证明助手和同时进行的工作。数学优先权、方法优先权和首次形式化分别未获确认。内核检查不能代替独立同行评审。
