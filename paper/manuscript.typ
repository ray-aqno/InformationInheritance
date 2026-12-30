#set document(title: "Minimal and Robust Probe Families for Deterministic Information Orders")
#let ink = rgb("#132f43")
#let sea = rgb("#006b66")
#let small(body) = text(font:"Lato",size:8.5pt,fill:sea,weight:"bold",body)
#set page(paper:"us-letter",margin:(x:1in,y:0.92in),
 header:context {if counter(page).get().first()>1 {small[INFORMATION INHERITANCE #h(1fr) DRAFT FOR REVIEW]}},
 footer:context {line(length:100%,stroke:0.45pt+rgb("#aac2c5")); v(4pt); small[DETERMINISTIC INFORMATION ORDERS #h(1fr) #counter(page).display("1 / 1",both:true)]})
#set text(font:"Libertinus Serif",size:11pt,fill:ink)
#set par(justify:true,leading:0.61em,spacing:0.86em)
#set heading(numbering:"1.")
#show heading: it => block(above:14pt,below:8pt)[#text(font:"Lato",weight:"bold",size:15pt,fill:ink)[#counter(heading).display() #h(4pt)#it.body]]
#let result(title,body) = block(width:100%,inset:(x:10pt,y:8pt),fill:rgb("#eff6f5"),stroke:(left:2pt+sea),breakable:false)[#text(weight:"bold",fill:sea)[#title.] #body]
#let tv = math.op("TV")
#let osc = math.op("osc")
#let done = box(width:6pt,height:6pt,fill:sea)
#small[RESEARCH ARTICLE #h(1fr) REVIEW DRAFT  ·  DECEMBER 2026]
#v(17pt)
#text(font:"Lato",size:23pt,weight:"bold")[Minimal and Robust Probe Families\ for Deterministic Information Orders]
#v(12pt)
#small[ABSTRACT]
#v(2pt)
A deterministic observation partitions a state space according to which states yield the same reading. We ask how many input distributions, chosen before the observations are known, suffice to recover the refinement order by comparing total variation distances between output laws. On $n ≥ 2$ states, every complete family has full column rank, and exactly $n$ probes suffice. We then characterize the tradeoff between coverage of the probability simplex and the smallest advantage available to witness a failed refinement. With a coordinate floor $ε$, put $t=1-n ε$. For any fixed number $m ≥ n$ of probes, the attainable covering radii $R$ and margins $M$ are precisely
$ 0 ≤ R ≤ t, quad max(0,t-min(n,3)R) ≤ M ≤ t-R. $
We construct a family for every point in this region. The rank obstruction and the region theorem have machine-checked proofs in Lean 4 with Mathlib.

= Introduction
Suppose two instruments read the same finite system. Can the second reproduce everything the first can report? If one can select individual states, it suffices to find a pair that the first instrument distinguishes and the second confuses. When inputs are distributions, a natural test is to compare how far apart the two instruments send the same pair of inputs.

We study a fixed experimental design. Each probe is a probability distribution over states. For each observation, the available scores are the total variation distances between its output laws for every pair of probes. A failure of refinement must produce a strict reversal in at least one of these scores. The witnessing pair can depend on the failure. The probe family cannot.

Two issues arise. First, $m$ probes generate up to $m(m-1)/2$ scores, but these scores share the same rows. We prove that no family with fewer than $n$ rows can suffice. Second, even invertible probe matrices can miss a failure. We characterize exactly how much detection margin can be guaranteed from a simple measure of coverage, and how much variation remains at fixed coverage.

Our results concern exact population laws. Counting probes is distinct from counting samples or estimating a distribution. If arbitrary numerical decoding of a law is permitted, even a single prior with masses proportional to distinct powers of two identifies every fiber by its mass. That procedure uses information outside our comparison model.

#pagebreak()
#set text(size:12.1pt)
= Observations and fixed probes
Let $S$ have $n ≥ 2$ states. Write $A$ for a deterministic function on $S$ with arbitrary reading labels, and $p A$ for the law of its reading under prior $p$. Define
$ A ≼ B quad <==> quad forall x,y in S, quad B(x)=B(y) ==> A(x)=A(y). $
Equivalently, $A$ factors through the attainable readings of $B$. The decoder sends $B(x)$ to $A(x)$, and the displayed implication makes this assignment well-defined. Identifying maps with identical fibers gives the partition lattice ordered by increasing information.

Write $P$ for an $m times n$ row-stochastic matrix with rows $p_i$, where $m ≥ 1$. Repetitions are allowed. For finite laws write
$ tv(p,q) = 1/2 sum_z abs(p(z)-q(z)) = max_E (p(E)-q(E)), quad
D_A(i,j)=tv(p_i A,p_j A). $
The event formula follows by taking all positive coordinates of $p-q$. Consequently, applying a function cannot increase TV, since output events pull back to input events. If $A ≼ B$, then $D_A ≤ D_B$ entrywise. We call $P$ *complete* if the converse holds for every $A,B$.

Define the guaranteed margin
$ M(P) = min_(A ⋠ B) max_(i,j) (D_A(i,j)-D_B(i,j)). $
There are finitely many partitions. The minimum therefore exists, and self-pairs give a nonnegative maximum for each failure. Completeness is equivalent to $M(P)>0$. Each comparison uses the same row pair for both observations.

*Relation to earlier comparisons.* Malacaria [1] characterizes partition refinement by several quantitative criteria across priors. Reading [2, Prop. 3.4] studies monotone coordinates that reverse every subcritical pair of a finite order. Here the coordinates have the particular form $D_A(i,j)$ generated by one common matrix. In the language of channel zonotopes [3, §2], if $A$ also denotes the deterministic channel matrix, then
$ D_A(i,j) = max_(u in [0,1]^k) (p_i-p_j) A u, $
where $k$ is the number of attainable readings. Thus the design determines a finite set of support directions. Its size is measured in generating rows.

The Dobrushin coefficient maximizes TV over pairs of rows [4]. Subtracting two separately maximized coefficients would give a different quantity. For three point-mass probes, the identity and the map merging just two states both have coefficient one. Their same-pair advantage is one on the merged pair.

#pagebreak()
= A rank obstruction and the minimum size
#result[Theorem 1 (rank)][
If $P$ is complete, then $P$ has column rank $n$. In particular, $m ≥ n$.
]
*Proof.* Suppose a nonconstant real function $v$ on $S$ has the same expectation under every row. Translate and scale it so that its minimum is zero at $y$ and its maximum is one at $x$. Let $A$ test membership in $\{x\}$ and let $B$ merge $x,y$ while keeping all other states distinct. Then $A ⋠ B$.

The function $g=v-1_(\{x\})$ takes values in $[0,1]$ and vanishes at both $x$ and $y$, so $g$ factors through $B$. For any rows $p,q$, equality of their expectations of $v$ gives
$ tv(p A,q A) = abs(p(x)-q(x)) = abs((p-q)g) ≤ tv(p B,q B). $
The last step follows by bounding the contribution of the positive part of the signed output law, and then reversing the sign. Hence no probe pair detects this failure. A nonzero vector in the kernel of $P$ would supply such a function, since $P$ preserves constants. #done

*Quantitative observation.* Writing $osc(v)=max v-min v$, the triangle inequality in the same argument gives
$ M(P) ≤ inf_(osc(v)=1) osc(P v). $
Indeed, after translating $v$ to minimum zero, the term $abs((p-q)v)$ remains as an additional upper bound on the advantage of the chosen failed comparison. This bound uses a minimum gain, whereas contraction coefficients concern maximum gain.

#result[Theorem 2 (minimum)][
Suppose every entry is at least $ε ≥ 0$ and $t=1-n ε>0$. For every $0<γ≤t$, the least number of probes permitting $M(P)≥γ$ is $n$.
]
*Proof.* Theorem 1 gives the lower bound. Use the $n$ canonical rows $v_x=ε bold(1)+t e_x$, where $e_x$ is a point mass. If $A ⋠ B$, choose $x,y$ separated by $A$ and merged by $B$. The common background cancels, giving $D_A(x,y)=t$ and $D_B(x,y)=0$. No pair of admissible rows has TV greater than $t$ since both contain the floor. #done

For positive floors these rows coincide with the matrix of generalized randomized response [5, §4], here used as a family of input priors. More generally the substitution $p=ε bold(1)+t q$ sends the ordinary simplex to the constrained simplex and scales all TV distances by $t$. If $t=0$, only the uniform prior remains and no positive gap is possible.

#pagebreak()
= Testing a given design
For $x in C$ and $y in S ∖ C$, let $A_C$ be the membership test for $C$ and $B_(x y)$ the map merging only $x$ and $y$. These two observations form a failed comparison. They are the subcritical pairs of this partition order in the sense of [2].

#result[Proposition 3 (cut and merge test)][
The minimum defining $M$ is unchanged when restricted to the pairs $(A_C,B_(x y))$ above.
]
*Proof.* For any $A ⋠ B$ choose $x,y$ separated by $A$ and merged by $B$. Take $C$ to be the fiber of $A$ containing $x$. Then $A_C ≼ A$ and $B ≼ B_(x y)$. For every pair of probes the reduced advantage is at most the original advantage. Maximizing over probe pairs preserves this inequality. The reverse bound on the minima follows by restriction. #done

For a row difference $d=p_i-p_j$ write $d(C)=sum_(z in C) d_z$. The reduced advantage equals
$ abs(d(C)) - 1/2 (abs(d_x+d_y)+sum_(z in S ∖ \{x,y\}) abs(d_z)). $
This formula follows by aggregating the two coordinates in the merged law. Complement symmetry leaves $binom(n,2) 2^(n-2)$ comparisons. For each comparison, a positive advantage requires one of the two signs of $d(C)$ to exceed $d(F)$ for every event $F$ containing both or neither of $x,y$. This describes two open convex cones in the zero-sum subspace. Completeness means that the available row differences meet every required union of cones.

*Full rank alone is insufficient.* Divide the rows $(1,1,8),(2,3,5),(3,4,3)$ by ten. The determinant is $-0.01$. The first two columns increase in the same order, so their contributions to the absolute difference always add without cancellation. Merging those states preserves every pairwise TV distance. The identity therefore fails to achieve a strict advantage over this merge.

*Equality tests can miss a strict TV reversal.* Consider the matrix
$ P = 1/40 mat(30,5,5;4,32,4;4,4,32). $
Merging the first two states keeps the third mass visible, so all three output laws remain distinct. Testing only whether two laws agree misses this loss. Section 5 gives $M(P)≥1/2$ using $ε=1/10$ and a radius of $1/20$. The cut and merge formula gives $M(P)=5/8$ by direct enumeration.

#pagebreak()
= Coverage and the attainable region
Fix $0 ≤ ε ≤ 1/n$. Define the covering radius from the canonical vertices to the available rows by
$ R(P)=max_(x in S) min_i tv(p_i,v_x)
  = t - min_(x in S) max_i (p_i(x)-ε). $
The second equality holds because $v_x$ exceeds $p_i$ only possibly at $x$. Thus $R$ requires a single pass through the matrix. Extra rows in the interior do not increase the radius.

#result[Theorem 4 (complete region)][
Fix $m≥n≥2$ and allow repeated rows. A family with exact radius $R$ and exact guaranteed margin $M$ exists if and only if
$ 0 ≤ R ≤ t, quad max(0,t-min(n,3)R) ≤ M ≤ t-R. $
]

*Necessity.* For the upper bound choose a state $x$ attaining the smallest column maximum. Compare its membership test with a constant reading. The greatest possible advantage is the range of column $x$, at most $t-R$.

For a failed comparison choose $x,y$ separated by $A$ and merged by $B$. Choose rows $p,q$ within $R$ of $v_x,v_y$ respectively. Data processing and the triangle inequality give $tv(p A,q A)≥t-2R$. After applying $B$, both laws contain the common floor pushed forward and at least $t-R$ additional mass on the shared reading. Their overlap is at least $n ε + t-R=1-R$, hence $tv(p B,q B)≤R$. This proves the lower bound $t-3R$. On two states $B$ is constant, improving it to $t-2R$. Nonnegativity gives the remaining bound. Section 6 proves sufficiency.

#let plot(k,title) = block(width:196pt,height:148pt)[
#place(dx:18pt,dy:0pt,small(title))
#place(dx:20pt,dy:22pt,polygon((0pt,0pt),(145pt,92pt),(145pt/k,92pt),fill:rgb("#bfe5df")))
#place(dx:20pt,dy:22pt,line(end:(145pt,92pt),stroke:1.35pt+ink))
#place(dx:20pt,dy:22pt,line(end:(145pt/k,92pt),stroke:1.35pt+sea))
#place(dx:20pt,dy:22pt,line(end:(0pt,92pt),stroke:0.6pt+ink))
#place(dx:20pt,dy:114pt,line(end:(145pt,0pt),stroke:0.6pt+ink))
#place(dx:0pt,dy:16pt,text(size:9pt)[$M/t$])
#place(dx:7pt,dy:111pt,text(size:9pt)[0])
#place(dx:19pt+145pt/k - 5pt,dy:119pt,text(size:9pt)[1/#k])
#place(dx:162pt,dy:119pt,text(size:9pt)[1])
#place(dx:172pt,dy:107pt,text(size:9pt)[$R/t$])
]
#align(center,grid(columns:2,gutter:15pt,plot(2,[TWO STATES]),plot(3,[THREE OR MORE STATES])))
#text(size:10.5pt)[*Figure 1.* Attainable pairs for $t>0$. Shading includes both boundaries. The upper edge has slope $-1$. The steeper edge reaches zero at $1/2$ or $1/3$. These are thresholds for coverage guarantees, not for the minimum number of probes.]

#pagebreak()
= Constructing every attainable pair
*Proof of sufficiency in Theorem 4.* Put $k=min(n,3)$. Given a pair in the stated region, define
$ a=t-R, quad d=(a-M)/(k-1). $
The upper bound on $M$ gives $d ≥ 0$. The lower bound gives $d ≤ R$, and $M≥0$ gives $d≤a$. Choose distinct states $x,y$. If available choose a third state $z$, otherwise set $z=y$. Define a map $H$ by $H(x)=z$, $H(y)=x$, and $H(i)=i$ for all other states. Take one row per state,
$ p_i = ε bold(1) + (R-d)e_y + a e_i + d e_(H(i)). $
Every row has mass $n ε + R+a=1$ and respects the floor. The diagonal excess is at least $a$ in every column. In column $x$, the largest excess is exactly $a$, since the only competing contribution is $d≤a$. Thus the radius is $t-a=R$.

The first two components form a common background, which cancels from every pairwise difference. Consider any cut separating $i,j$ and the corresponding merge. The cut receives a contrast of magnitude at least $a-d$ from rows $i,j$. The merge cancels the diagonal part, leaving distance at most $d$, or zero in the binary case. Proposition 3 now gives a guaranteed margin of at least $a-(k-1)d=M$.

To see why a larger margin is impossible, take the cut isolating $x$ and merge $x,y$. For $n≥3$ the residual event masses after removing the common background are
#align(center,table(columns:(1.6in,1.4in,1.4in),inset:6pt,stroke:none,
table.hline(stroke:0.7pt+ink),
[*Probe row*],[*Cut $\{x\}$*],[*Event $\{x,y\}$*],
table.hline(stroke:0.4pt+ink),
[$x$],[$a$],[$a$],[$y$],[$d$],[$a+d$],[Any other state],[$0$],[$0$],
table.hline(stroke:0.7pt+ink)))
The last event is visible after merging. For rows $x,y$ its contrast bounds the advantage above by $(a-d)-d=M$. Against an outside row, either distinguished row gives nonpositive advantage. Two outside rows give zero cut contrast. When $n=2$ the merge is constant and the cut difference is $a-d=M$. Repeating any rows preserves both extrema and realizes every $m≥n$. #done

*Example.* For $n=3$, $ε=0.1$, and $R=0.2$, the interval of margins is $[0.1,0.5]$. Choosing $M=0.3$ yields $a=0.5$ and $d=0.1$. The rows are $(0.6,0.2,0.2)$, $(0.2,0.7,0.1)$ and $(0.1,0.2,0.7)$.

#pagebreak()
= What coverage leaves undetermined
Let $K$ be the convex hull of the probe rows and $Delta_ε$ the floor-constrained simplex. The TV Hausdorff distance between $K$ and $Delta_ε$ equals $R$. Indeed, $K subset.eq Delta_ε$ and the distance from $v_x$ to any admissible row is affine in that row. Minimizing over $K$ therefore gives the same value as minimizing over the original rows. For an arbitrary mixture of vertices, mix their nearest available rows in the same proportions. Convexity of TV bounds the distance by $R$. This identifies a connection to the channel input-equivalence geometry of Nasser [6].

The margin retains information that the row hull discards. Take three common rows $(0,0,4),(0,2,2),(2,2,0)$ in units of quarters. Add a fourth row, either $(0,1,3)$ or $(1,1,2)$, also in quarters. Both additions are midpoints of existing rows. Each design has radius $1/2$ at zero floor.

With the first addition, the first two coordinates vary in the same order and the margin vanishes. With the second, every pair of states admits a pair of rows differing by a transfer of at least $1/4$ between just those states. Such a pair witnesses any failure separating those states before merging them. Isolating the first state against merging the first two gives advantage at most $1/4$ by the formula in Section 4. The second margin is exactly $1/4$. Thus replacing the specified rows with their convex hull changes the testing problem.

= Verification and limitations
The accompanying InformationInheritance development uses Lean 4.19.0 and Mathlib v4.19.0. It represents observations by maps with bundled output types and accessibility by reverse kernel inclusion. Under the finite hypotheses here, total variation is the supremum over events of the absolute mass difference. The following declarations are in the namespace `InformationInheritance`.

#text(size:10.5pt)[
#table(columns:(1.4in,1fr),stroke:none,inset:4pt,
[Rank and minimum],[`Tests.full_rank`, `minimum_positive_margin`],
[Extremal tests],[`margin_iff_cuts`, `tests_iff_contrasts`],
[Exact region],[`Region.attainable_iff`],
[Attainment],[`Region.Design.radius`, `Region.Design.exact_margin`])
]
The quantitative oscillation inequality and the hull comparison are analytical arguments in this manuscript. The formal rank proof uses the constant-expectation case. The exact numerical examples have separate rational checks. The results address deterministic maps and exact population comparisons. For estimated distances a positive margin supplies a tolerance, but converting that tolerance into a sampling guarantee requires an observation model.

#pagebreak()
= Discussion
The minimum size and coverage results answer different design questions. A rank-deficient family necessarily misses some failed refinement. Full rank leaves open whether its row differences include directions that witness every such failure. The exact cut criterion answers that question at exponential cost in the number of states. The radius instead yields a certificate from the column maxima alone.

Theorem 4 quantifies the limits of this certificate. If the required margin is $γ>0$, coverage suffices whenever $γ+min(n,3)R≤t$, and the target is impossible whenever $γ+R>t$. Between these tests, designs at the same radius can meet or miss the target. No criterion using only that radius can classify all such designs. Whether one can decide completeness efficiently from the full matrix remains open in this study.

*Stability under changes in the design.* If each row of $P$ moves by at most $δ$ in TV to form $Q$, then $abs(M(P)-M(Q))≤4δ$. Indeed each of the two output distances changes by at most $2δ$ by data processing and the triangle inequality. Taking maxima and minima preserves the uniform error bound. The factor three in Theorem 4 exploits the extra common mass visible after a merge and concerns distance from the canonical vertices.

The construction uses the same canonical endpoint as randomized response and the elementary cancellation of a shared component, a technique also used in common-mass decompositions [7]. Its purpose here is to attain two prescribed functionals simultaneously. Our results do not imply that an observation determines a preferred probability law. They describe how a chosen family of laws can reveal deterministic distinctions.

#v(10pt)
#text(font:"Lato",size:15pt,weight:"bold")[References]
#v(6pt)
#let ref(n,url,body) = block(inset:(left:22pt),above:8pt)[#place(dx:-22pt,small([\[#n\]]))#text(size:11pt)[#link(url)[#body]]]
#ref(1,"https://arxiv.org/abs/1101.3453")[P. Malacaria (2011). Algebraic foundations for information theoretical, probabilistic and guessability measures of information flow. arXiv:1101.3453.]
#ref(2,"https://arxiv.org/abs/math/0305336")[N. Reading (2003). The order dimension of the poset of regions in a hyperplane arrangement. arXiv:math/0305336.]
#ref(3,"https://arxiv.org/abs/1401.3146")[N. Bertschinger and J. Rauh (2014). The Blackwell relation defines no lattice. arXiv:1401.3146.]
#ref(4,"https://arxiv.org/abs/2309.08475")[A. Makur and J. Singh (2024). Doeblin coefficients and related measures. arXiv:2309.08475v2.]
#ref(5,"https://proceedings.mlr.press/v48/kairouz16.html")[P. Kairouz, K. Bonawitz and D. Ramage (2016). Discrete distribution estimation under local privacy. Proceedings of Machine Learning Research 48.]
#ref(6,"https://arxiv.org/abs/1702.00727")[R. Nasser (2017). On the input-degradedness and input-equivalence between channels. arXiv:1702.00727.]
#ref(7,"https://arxiv.org/abs/1903.02837")[B. Balle, J. Bell, A. Gascón and K. Nissim (2019). The privacy blanket of the shuffle model. arXiv:1903.02837.]
