# How many distinct columns does a prescribed colouring need?

**QingCaiA · 13 December 2026**

Research, proofs and writing with OpenAI Codex. [Chinese summary](README.zh-CN.md) · [Proof index](CLAIMS.md) · [Prior work](PRIORITY.md)

## 1. Two questions about a cut

An edge-colouring of the complete graph has histogram $w=(w_1,\ldots,w_k)$ if label $i$ occurs on exactly $w_i$ unordered edges. Zero counts are allowed. A subgraph is rainbow if its edges have pairwise different colours. Call an induced colouring Gallai if it has no rainbow triangle.

Fix an integer $p\ge0$. We ask for a partition $V=X\sqcup Y$ with Gallai interiors and **at most $p$ distinct columns** in the $X$ by $Y$ matrix of crossing colours. Equivalently, divide $Y$ into at most $p$ classes so that every $x\in X$ sees any one class in one colour. The partition, the class sizes and the colouring may depend on the entire histogram. Either side may be empty. No two different rows have to agree. The formal upper construction even excludes every rainbow cycle of length at least three inside either part. Write $T_p$ for this latter condition with the same column restriction.

Let $N(P,k)$ be the least natural number $N$ such that **at every** $n\ge N$, **each** ordered nonnegative integer histogram of total $\binom n2$ has a realization with property $P$. Only eventual existence is needed in the following theorem. This uses the quantifiers of [Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606#page=2) with a structural property in place of avoiding one graph.

### A relaxation

Put $A=\lfloor n^2/k\rfloor+1$ and $e_*=\lfloor256 A(1+\ln n)\rfloor$. Use $\ln 0=0$ in auxiliary formulas. Define $R_p$ by the following requirements.

* Take disjoint $X,Y$ with Gallai interiors. Omit $z=n-|X|-|Y|$ vertices.
* In $X\times Y$, except for a set $E$ of crossing edges, cover all entries by a family $\mathcal F$ of at most $np$ monochromatic subsets of the rectangle. The subsets may overlap, cross rows and have arbitrary shapes. At most $p$ distinct cardinalities occur.
* Require $nz+|E|\le e_*$. Every edge still counts towards its prescribed quota. Omitted vertices need satisfy no further conditions.

Using one subset for each row and each column class proves $T_p\Rightarrow R_p$. In particular the ordinary Gallai-interior, common-column question is between these two requirements. The proof uses the two implications directly and needs no cycle characterization of Gallai colourings.

**Theorem A (fixed number of groups).** Put

$$
q_p=(k/\ln k)^{1/(p+2)},\qquad s_p=kq_p.
$$

For every fixed $p$ there are integers $L,M>0$ such that for all sufficiently large $k$, **simultaneously for every property** $T_p\Rightarrow P\Rightarrow R_p$,

$$
s_p/L<N(P,k)\le M s_p.
$$

For example the templates with two and three groups have scales $k(k/\ln k)^{1/4}$ and $k(k/\ln k)^{1/5}$. At $n=\lfloor s_p/L\rfloor$ all histograms admit $T_{p+1}$, yet one realizable histogram admits no $R_p$ in any realization. For each fixed $D\ge0$, eventually $D s_{p+1}<s_p$. See [classification](Rainbow/Results.lean), [gap and separation](Rainbow/Gap.lean).

**Theorem B (linear order).** Fix an integer $C\ge640$. At $n=Ck$ let $p_*(k)$ be the least number of groups for which every histogram admits $T_p$. For all sufficiently large $k$,

$$
\lfloor\log_2 k\rfloor <4((16C+1)p_*(k)+2),
\qquad p_*(k)\le\lfloor\log_{64}k\rfloor+1 .
$$

The lower obstruction works at every fixed integer $C\ge2$. A single histogram works against all $p$ below the displayed limit. The upper construction works at every $n\ge640k$ once $k\ge4096$. See [linear_order](Rainbow/Linear.lean). This result does not follow by varying $p$ in Theorem A. Its constants and eventual range depend on $p$.

**Graph interpretation.** In a rainbow copy of any graph $H$, the preimages of $X,Y$ induce forests. On the preimage of $Y$, join two vertices whenever they share a neighbour in the preimage of $X$. The resulting graph is $p$-colourable. Indeed, two neighbours of the same outside vertex in the same class would repeat an edge colour. A cycle in either side would map to a rainbow cycle there. Thus one realization from the upper bound simultaneously avoids every graph without such a division. The exact [pullback](Rainbow/Transfer.lean) compares undirected edges up to reversal and allows non-induced copies.

This is a sufficient avoidance test. The lower bounds concern colourings that admit specified decompositions. A colouring outside $R_p$ has no such decomposition, which by itself exhibits no particular rainbow graph. Theorem A therefore gives a hierarchy of realization problems. Whether specific fixed graphs attain the new scales is left open.

## 2. Funding a cut with an arbitrary auxiliary problem

The upper bound adapts [Wu–Yan, §4](https://arxiv.org/pdf/2309.05606#page=7) and the [one-group construction](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/PAPER.md). We give the details because adding independent one-group constructions would repeatedly charge the same reserve.

A pool is a set of attainable integer histograms on $k$ labels. Say that it is ready at volume $C_0$ if it contains every histogram of that total. Combine two pools by coordinatewise addition. A **cut plan** for a clique recursively joins two smaller planned cliques by a monochromatic complete bipartite graph, starting with cliques on at most one vertex. Every crossing cycle uses the cut colour at least twice. Denote this pool by $P_x$ on $x$ vertices and put $b(x)=\binom x2$.

An auxiliary pool $Q$ absorbs at $(s,D)$ if, for every $C_0\ge s$ and every pool ready at $C_0$, adding $Q$ gives readiness at $C_0+D$. This is the entire input about the auxiliary problem.

**Lemma 1 ([universal_plan](Rainbow/Stack.lean)).** Suppose $r\ge64$, $r^2\le k$, $N=8kr$, $Q$ absorbs at $(ku,D)$, and

$$
128u\le r^2\ln r,\qquad k^2\le ku+D,\qquad D\le(kr)^2.
$$

Then $P_N+Q$ is ready at $b(N)+D$.

*Proof.* We use two elementary reserve facts from [UpperCuts](Rainbow/UpperCuts.lean).

1. Given $k$ cliques of order $r$, peel one vertex at a time from a largest remaining clique. At current maximum $t\ge2$ every other order is at least $t-1$. Total remaining demand is at least $k b(t-1)+t-1>k(t-2)$, so some label can pay $t-1$ on a star. This proves readiness.
2. A ready reserve of volume $C_0$ can absorb a clique of order $t$ by successive stars if $C_0\ge kt$ or $C_0\ge k^2$. For a current star of size $z>0$, $b(z+1)+C_0>kz$ by either bound, using $2kz\le k^2+z^2$ in the second case.

Set $B=kr^2$. Split off $k$ cliques of order $r$, paying each cut $yr$ in one colour, with $y\ge7kr$ vertices left after it. The remaining demand before this cut exceeds $kyr$. Leave the interiors of the small cliques unfilled. At current large order $x$ and reserved volume $C_0$ the demand totals $b(x)+C_0+D$.

At $x=7kr$, balances of at least $B$ contribute at least $17(kr)^2$ by subtracting at most $kB$. Spend only balances in $[N,B)$ on stars while any remain. The stated large total stays intact. Since $D\le(kr)^2$ and $C_0=k b(r)$, the order after trimming is $X_0\ge4kr$.

Until $C_0\ge ku$, maintain the gap $[N,B)$ and

$$
B\ln(X_0/x)\le16 C_0.
$$

If $x<16k$ or $b(x)\le kN$, then $x^2\le64k^2 r$ and $x^4r\le X_0^4$ since $r\ge64$. The potential already gives $C_0\ge B\ln r/64\ge ku$. Otherwise some balance $e\ge B$ exists. Choose the greatest $t\le b(r)$ with $t(x-t)\le L_0$, where $L_0=B$ for $e\ge2B$ and $L_0=e$ otherwise. The inequalities $4x\le B$, $b(r)\le k$ and $b(r)(x-b(r))>2B$ imply $2\le t<b(r)$. With $y=x-t$ we have $t\le y$ and $L_0<ty+y$. The payment $ty$ preserves the gap and $B\le4ty$. Add the new order-$t$ clique to the reserve by fact 2, since $kt\le k b(r)$. The potential increment satisfies

$$
B\ln(x/y)\le Bt/y\le4t^2\le16 b(t).
$$

Each step decreases $x$. On reaching $C_0\ge ku$, add $Q$ and finish by fact 2 since $C_0+D\ge k^2$. All payments give a cut plan upon reversing the splits. The arbitrary auxiliary pool commutes with reserving another clique by associativity of addition. This proves the lemma. [Gap calculation](Rainbow/UpperSplit.lean) · [Induction](Rainbow/Absorb.lean)

### 2.1. The cost of a layer

If $N$ payments of width $t>0$ are appended, an earlier ready volume of $kt$ suffices. While any payment remains, total demand exceeds $kt$ and some colour pays $t$. Thus a system absorbing at $(s,D)$ moves to $(s,D+Nt)$ whenever $kt\le s+D$. The relevant quantity is the **total already usable**. For fixed indivisible payments the exact criterion, including rounding, is in §6.

Take $u_j=\lfloor k/r^j\rfloor+1$. Start at $s=ku_p$ with no payments. Append widths $u_p,u_{p-1},\ldots,u_1$, each repeated $N$ times. The inequality $ku_j\le N u_{j+1}$ follows from Euclidean division. Consequently the final volume $s+NU$ is at least $k^2$, where $U$ is the sum of the widths. For $p=0$ this follows already from $u_0=k+1$. The [stack induction](Rainbow/Stack.lean) also gives $U+2\lfloor k/r^p\rfloor\le2k+p$, by $2\lfloor k/r^{j+1}\rfloor\le\lfloor k/r^j\rfloor$.

For $p\le k$ we have $U\le3k$, so $NU\le(kr)^2$. Apply Lemma 1. For each $x\ge N$, extend the outside plan and its payments one vertex at a time. At order $x+1$, a colour can pay $x+U$ by averaging. Use $x$ for the star and the same colour for all the new row payments. Now the ready outside volume $b(x)+xU\ge k^2$ also pays for a cut plan on $Y$ of size $U$ by fact 2. This last step permits large $Y$, even when its whole interior cannot be bought in one colour.

For each layer assign the prescribed number of payments of each label bijectively to the $x$ rows and give its columns their common label in that row. The resulting matrix has at most $p$ column types. Both internal plans and every row count are realized exactly, as proved in [paint](Rainbow/Paint.lean). We have shown the finite criterion

$$
64\le r,\quad r^2\le k,\quad p\le k,\quad
128(\lfloor k/r^p\rfloor+1)\le r^2\ln r
\quad\Longrightarrow\quad
T_p\text{ is available for every histogram at all }n\ge10kr.
$$

Here $10kr\ge N+U$. For fixed $p$, put $B_0=2048(p+3)$ and $r=\lfloor B_0 q_p\rfloor$. Eventually $\ln k\ge B_0^2$, $\ln k\le q_p$ and $\ln k\le(p+3)\ln q_p$, using $(\ln k)^{p+3}\le k$. Then $r^2\le k$ and $k/r^p\le q_p^2\ln k$. The reserve inequality follows from $r\ge256(p+3)q_p$. This gives $M=10B_0$. For the linear upper bound set $r=64$ and $p=1+\lfloor\log_{64} k\rfloor$, so the first width is one. [Integer estimates](Rainbow/UpperSizes.lean) · [Finite result](Rainbow/Upper.lean) · [Linear case](Rainbow/Gap.lean)

## 3. Forcing many widths in one realization

For $S$ a vertex set and $D$ a set of labels, let $m_D(S)$ count **ordered** edges inside $S$ with colour in $D$. Caps and quotas always count **unordered** edges. Let $R_D$ count the edges of $X\times Y$ in $D$, once each. Use $B(b,a)$ for the sum of the sizes of all members of $\mathcal F$ whose size belongs to $(b,a]$. Repeated coverage contributes repeatedly to this sum.

**Lemma 2 (interval cost).** Suppose $X,Y$ are disjoint, the crossing rectangle is covered by monochromatic subsets and exceptions $E$, and each colour in $D$ has at most $a$ edges in $X\cup Y$. For every integer $b\ge0$,

$$
m_D(X\cup Y)\le m_D(X)+m_D(Y)+
  2\big(|E|+|\mathcal F|b+B(b,a)\big).
$$

Indeed, a covering set meeting the chosen colours has size at most $a$. Charge at most $b$ to each small set and its whole size to each set in the interval. Use the exact identity $m_D(X\cup Y)=m_D(X)+m_D(Y)+2R_D$. [Proof](Rainbow/Charge.lean) · [Rectangular version](Rainbow/Cover.lean)

This input does not require a forbidden graph, a common labelling, disjoint packets or a global cap. For example, to apply it to a different extremal colouring problem, supply upper bounds on the two internal counts, a bound on the number of monochromatic sets across the cut and a lower bound on retained palette mass. A positive deficit forces a width in the indicated interval. The [widths lemma](Rainbow/Charge.lean) charges disjoint intervals injectively to distinct widths.

### 3.1. Internal cost for Gallai colourings

**Lemma 3 ([inside](Rainbow/Inside.lean)).** In a Gallai colouring on $S$ with global cap $A$ and cap $a\ge1$ on each colour of $D$,

$$
m_D(S)\le256a^2+64A(1+\ln |S|).
$$

*Proof.* In a current set of order $v>16a$, some monochromatic star has more than $v/8$ leaves. To see this, suppose every monochromatic degree is at most $s=\lfloor v/8\rfloor$. Fix a vertex $x$. For each $y\ne x$, among the $v-2$ other vertices $z$ at most $2s$ have $xz$ or $yz$ in the colour of $xy$. All the rest have $c(x,z)=c(y,z)$. Counting the latter pairs by $z$ gives at most $(v-1)s$, contradicting $v-2-2s>s$. This is the triangle case of [big_star](Rainbow/Star.lean).

Take the centre $x$, star colour $i$ and leaf set $Z$. The colour $i$ is outside $D$. Each of the $d$ neighbours $y$ of $x$ in $D$ must see every $z\in Z$ in colour $i$ or $c(x,y)$. At most $a$ of them use $c(x,y)$. Counting ordered edges of colour $i$ gives $d(|Z|-a)\le2A$, whence $vd\le32A$. Remove $x$ at cost $2d$ and repeat. At order at most $16a$ pay the square of the remaining order. The sum of $1/v$ is bounded by $1+\ln |S|$, as in [harmonic](Rainbow/Harmonic.lean). No relation such as $A\le a^2$ is needed.

**Corollary ([profile_error](Rainbow/Lower.lean)).** Suppose $m$ labels each have quota $a\ge1$ in the whole graph, and the following inequalities hold.

$$
2048a\le m,\quad 8|\mathcal F|b\le ma,\quad
1024A(1+\ln n)\le ma,\quad 4(|E|+nz)\le ma.
$$

For any two retained Gallai sides with a crossing cover as above,

$$
4B(b,a)\ge ma.
$$

Indeed the omitted vertices cost at most $2nz$ ordered edges. Each side costs at most $ma/4$ by Lemma 3. Lemma 2 gives the claim with slack. The more flexible [volume](Rainbow/Charge.lean) accepts any ordered-mass deficit bounded by $2\delta$ and leaves the exception term explicit.

### 3.2. The order of choices

A failed test for a fixed list of widths would allow the adversary to change the list after seeing the histogram. Instead, choose integers $t,u\ge1$ and assign **simultaneously** the quotas

$$
a_j=t u^j,\qquad 0\le j\le p,
$$

each to a disjoint group of $m$ labels. Require $2k\le n$, $k\ge1$, $2(p+1)m\le k$ and $a_p\le k$. At most $k/2$ labels have been used, each costing at most $k$. This fits the total. Divide the remainder as evenly as possible over the unused labels. Every quota is at most $A=\lfloor n^2/k\rfloor+1$. The [prescription theorem](Rainbow/Ladder.lean) permits any sequence with these cardinality and cap bounds. An unrestricted realization follows by labelling an enumeration of unordered pairs.

Use the disjoint intervals $(0,t]$ and $(a_{j-1},a_j]$ for $1\le j\le p$. If

$$
2048a_p\le m,\qquad 8pn\le mu,\qquad
1024 A(1+\ln n)\le mt,
$$

the corollary applies to every interval, with $|\mathcal F|\le np$ and $nz+|E|\le\lfloor mt/4\rfloor$. In particular it applies to $e_*$. Each interval requires positive volume. This contradicts a list of at most $p$ different sizes. Even the partition into two retained sides was arbitrary. This proves [finite_lower](Rainbow/Lower.lean).

### 3.3. Optimizing the scales

With $p$ fixed, write $q=q_p$, $P_0=2(p+1)$, $B_1=16384P_0$ and $L=B_1(p+1)$. Take

$$
n=\lfloor kq/L\rfloor,\quad m=\lfloor k/P_0\rfloor,\quad
u=\lfloor q\rfloor,\quad t=\lceil q^2\ln k/B_1\rceil .
$$

Eventually $q\ge\ln k\ge2L$, $2k\le n\le k^2$, $q\le2u$ and $8192 k\le B_1m$. Since $q^{p+2}\ln k=k$, we have $B_1tu^p\le2k$. Also $nB_1p\le kq\le2ku$, so the width condition holds. Finally $Ak\le2n^2$ and $1+\ln n\le3\ln k$ give $1024A(1+\ln n)\le6144 kq^2\ln k/B_1^2\le mt$. All inequalities with rounding are checked in [LowerSizes](Rainbow/LowerSizes.lean).

The two logarithmic terms now have explicit sources. On the construction side $r^2\ln r$ measures the reserve accumulated across cuts, and each extra width divides the necessary initial payment by roughly $r$. On the obstruction side, the first quota must overcome the harmonic internal estimate. Each subsequent quota must overcome the maximum crossing cost at the preceding width. The first level costs about $q^2\ln k$, the last about $q^p$ times that. Both optimizations lead to $q^{p+2}\ln k=k$. This argument gives no independent freedom to prescribe a second logarithm or an arbitrary power.

A bad histogram at $\lfloor s_p/L\rfloor$ forces the least starting order to exceed $s_p/L$. The upper construction supplies an admissible starting order. Well-ordering gives the least one. This proves Theorem A for every intermediate property, with no monotonicity assumption at individual orders. The identity $q_p^{p+2}=q_{p+1}^{p+2}q_{p+1}$ and $q_{p+1}\to\infty$ yield the gap. Apply the upper bound for $p+1$ at the lower witness for $p$ to obtain the separation.

## 4. A different obstruction at linear order

Counting intervals alone loses power when many levels compete for the same $k$ labels. We now use exact additivity of the crossing counts. The relaxed cover allows overlaps, so this part is stated for $T_p$.

**Lemma 4 ([price](Rainbow/Price.lean)).** Suppose a histogram $w$ of cap $A$ admits $T_p$ on $n\ge1$ vertices. For **each** integer $d\ge0$ there is a single set $S$ of at most $2^{p+d}$ integers with the following property, simultaneously for all $r\ge0,a\ge1$. If $D$ consists of labels $i$ with $w_i\le a$ and

$$
S\cap(w_i-r,w_i]=\varnothing ,
$$

then $|D|=x+y$ for nonnegative integers satisfying

$$
x(d+1)\le np,\qquad yr\le256a^2+64A(1+\ln n).
$$

*Proof.* Keep all row and class indices, even when two classes have equal size. The [crossing histogram](Rainbow/Histogram.lean) is an exact partition into at most $np$ payments with at most $p$ distinct widths. Take the possible sums of at most $d$ widths with repetition. A binary tree of depth at most $p+d$ suffices to include these sums. At any node choose one remaining width. Either discard the width or use it once and decrement the number of available summands. Stop when one of the resources is exhausted. [Spectrum](Rainbow/Spectrum.lean) formalizes the two bounds needed here.

At most $x$ labels, with $x(d+1)\le np$, can use more than $d$ payments. Take precisely those in $D$ for $x$. Each of the other $y$ labels has crossing count in $S$, hence at least $r$ edges inside the two parts combined. Apply Lemma 3 on both sides to these labels and divide the ordered count by two. The same $S$ works before $D,r,a$ are chosen.

### Proof of Theorem B

Use $n=Ck$ and

$$
r=2^{\lfloor\lfloor\log_2 k\rfloor/4\rfloor},\qquad
m=\lfloor k/(2r)\rfloor.
$$

Then $r^4\le k<(2r)^4$. Eventually $2rm\le k\le4rm$, $r\ge16384$ and $4096 A(1+\ln n)\le kr$. For the last inequality, $A\le(C^2+1)k$ and eventually $(\ln k)^8\le k$, giving $(\ln k)^2\le2r$. See [linearSizes](Rainbow/LinearSizes.lean).

Prescribe $r$ groups of $m$ labels, with values $r,2r,\ldots,r^2$, completing the histogram as in §3.2. Consider any realization in $T_p$ and put $d=16Cp$. At most $|S|$ of the $r$ disjoint intervals $(jr,(j+1)r]$, $0\le j<r$, contain a member of $S$. Include in $D$ all labels from the missed groups. Lemma 4 with $a=r^2$ gives

$$
16x\le k,\qquad yr\le256r^4+64A(1+\ln n)\le kr/32 .
$$

The first bound also holds when $p=0$, since then $x=0$. Consequently $|D|\le k/8\le rm/2$. At least half the intervals must be hit. Thus $r\le 2|S|\le 2^{1+(16C+1)p}$, which gives the stated strict lower inequality after rounding. The upper bound is the final construction in §2.1. [Linear proof](Rainbow/Linear.lean)

## 5. What can be transferred

* For another rainbow target, the input to [simultaneous](Rainbow/Upper.lean) is an exact histogram above the given starting order. Its output is one colouring for all forbidden targets failing the forest and strong-colouring test. A structural test on a single copy does not reconstruct the global column classes.
* For a different extremal problem on a cut, [interval_cost](Rainbow/Charge.lean) accepts an upper bound on each chosen colour in the retained region. Use a separate internal theorem for the parts. Exceptions in the crossing rectangle and losses before reaching the rectangle have separate costs. Deleting arbitrary internal edges can destroy the monochromatic-star argument. Such deletion is outside Theorem A.
* For an exact allocation problem, certify absorption of an auxiliary pool and use Lemma 1 without a graph on the auxiliary side. For lower bounds with a true partition, the proof of Lemma 4 indicates how to replace a list of separated levels by a set of attainable sums. Counting sums with multiplicity as if every ordering gave a new total would lose the exponential bound needed for Theorem B.

## 6. Fixed payments and a boundary case

For clarity we separate a classical greedy argument from the adaptive obstruction. If a fixed family of **positive** integer payments has weights $w_i$, then it can meet every demand vector on $k\ge1$ accounts of the same total exactly if and only if for each occurring value $t$,

$$
\sum_{w_i<t}w_i\ \ge\ (k-1)(t-1).
$$

If the inequality fails, let the first $k-1$ demands sum to one more than the left side, each at most $t-1$, and put the remainder in the last account. Only payments smaller than $t$ can go to the first accounts. Conversely, distribute in decreasing order. When a payment of size $t$ is next, at least $t+(k-1)(t-1)>k(t-1)$ remains, so some account can accept it. See [exact_cost](Rainbow/Coins.lean).

[Bogdanov's 2019 answer, Step 1](https://mathoverflow.net/questions/338888/dividing-a-chocolate-bar-into-any-proportions/345971#345971) already gives the prefix idea and decreasing greedy argument. Its displayed test is restricted to thresholds $s$ with $(k-1)s\le L$ for total $L$. Taken literally that range is insufficient. For every $k\ge5$ take $k-1$ unit pieces and one piece of size three. Then $L=k+2<2(k-1)$, so the restricted test only checks zero and one and passes. At the occurring value $t=3$ the full test requires $2(k-1)$, which fails. The [formal counterexample](Supplement/Boundary.lean) concerns the stated criterion only. No inference about the answer's optimization algorithm is needed here.

[Attribution](NOTICE.md) · [Verification](verification/check.txt) · [Combined replay](verification/boundary.txt) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
