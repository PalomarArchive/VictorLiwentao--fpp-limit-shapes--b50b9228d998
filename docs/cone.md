# Contact with the diamond in §§6–8 of #326

The interpolation proofs need to be able to place a jump in the edge
distribution between two prescribed directions. For
$v(s)=((1+s)/2,(1-s)/2)$ with $0\le s\le1$, write $p(s)$ for the
smallest probability of weight one for which the time constant of the
law on $\{1,2\}$ at $v(s)$ is one. Then
[diamond_contact](../ProofAtlas/FPP/ContactCriterion.lean) proves

* $0<p(0)$, $p(1)=1$, and $p$ is strictly increasing and 1-Lipschitz.
* For any bounded edge law supported in $[1,\infty)$, contact at
  $v(s)$ is equivalent to mass at least $p(s)$ at one.

This gives the endpoints of all the contact intervals used in the draft
by taking the inverse of a continuous strictly increasing function. The
proof works with directional times throughout and does not need an
identification of $p(0)$ with a separately defined oriented percolation
critical probability. The bond threshold in the original admissibility
condition is for undirected edges.

## From contact to a limiting right edge

[Thresholds](../ProofAtlas/FPP/Thresholds.lean) gives existence of the
minimum, using continuity of the time constant and the all-open law.
[Contact](../ProofAtlas/FPP/Contact.lean) compares arbitrary bounded laws
to the two-point family. One cannot suppose there is a gap above one.
Truncating at a small positive excess and passing to the limit supplies
the necessary bound even for atoms accumulating at one.

Use time $x_1+x_2$ and the entire left half-line of starts at time zero.
For a path of open east and north steps let $R_n$ be the rightmost
first coordinate attained at time $n$, clipped below at zero.
The [strip argument](detours.md) proves $2\mathbb E R_n-n\ge sn$
at contact. It also proves the analogous statement for arbitrary
negative clipping levels. The opposite asymptotic bound at the last
contact $b$ follows from [RightUpper](../ProofAtlas/FPP/RightUpper.lean).
Only starts within distance $n$ can reach positive first coordinate.
Approximate these starts by a fixed finite grid on the scale of $n$ and
apply the uniform shape estimate from each grid point. A path with
signed speed above $b+\delta$ would give time one in a region with a
strict positive excess. [RightConvergence](../ProofAtlas/FPP/RightConvergence.lean)
uses boundedness and the mean inequality to obtain convergence in L¹
and in probability. [StrictThreshold](../ProofAtlas/FPP/StrictThreshold.lean)
supplies a last contact whenever there is at least one.

## Strict increase

Fix $0\le a<b$. To keep contact at $a$ after *decreasing* the open
probability, it suffices to find arbitrarily long open paths from a
bounded set of starts, with signed speed at least $a$, with positive
probability. This is proved in [LongForward](../ProofAtlas/FPP/LongForward.lean).

1. Set $k=\lfloor bn\rfloor$. A [tube](../ProofAtlas/FPP/Tube.lean)
   requires an actual path whose first coordinate at times $8ni$ differs
   from $(4n+4k)i$ by at most $k$. For any fixed number of ticks this
   has probability tending to one. [TubeLimit](../ProofAtlas/FPP/TubeLimit.lean)
   simultaneously bounds advances in the necessary prefix and suffix
   windows. These bounds constrain the intermediate positions of a
   single attaining path.
2. [Junction](../ProofAtlas/FPP/Junction.lean) requires a reflected
   three-tick tube at each center and a forward tube of $q+3$ ticks
   launched at relative position $(8n-12k,8n+12k)$. Adjacent centers
   are $q+4$ ticks apart with first coordinate advance
   $4n(q+4)+4kq\pm k$. At the new center the incoming path crosses the
   reflected path in its first tick. The outgoing path crosses in the
   third. This order allows the two connections to be concatenated
   without ever reversing an edge.
3. [MeshColor](../ProofAtlas/FPP/MeshColor.lean) separates centers by
   coloring the time and first coordinate of the coarse lattice. Choose
   $a<c<b$, then $q$ with $a(q+4)<c(q-1)$, then $H$ with
   $2(8q+60)<Hc$. For large $n$ one has $k\ge cn$, so equal colors
   have disjoint windows. The number of colors is fixed before the
   scale tends to infinity. [HighMesh](../ProofAtlas/FPP/HighMesh.lean)
   uses continuity of finite events to retain the required small failure
   probability at some smaller open probability.
4. The [contour estimate](crossing-events.md) gives a positive chance of
   reaching arbitrarily late coarse sites.
   [ForwardMesh](../ProofAtlas/FPP/ForwardMesh.lean) transfers this to
   directed paths of asymptotic signed speed at least
   $2(4kq-k)/(8n(q+4))$. [Cone](../ProofAtlas/FPP/Cone.lean) checks the
   constants and applies this construction at the maximal contact,
   proving strict increase including the endpoints.

## Continuity with an explicit constant

To change the open probability from $p$ to $q\ge p$, couple all edges
by common uniform draws and change one time layer at a time. For a past
rightmost position $x$, its east step changes with probability $q-p$.
Compare the future endpoints from half-lines ending at $x+1$ and $x$.
If the first endpoint is larger, a path attaining it must originate at
$x+1$ itself. [Pivotal](../ProofAtlas/FPP/Pivotal.lean) turns this into
a pointwise lower bound on the gain, including truncation at the left
boundary. [SprinkleLaw](../ProofAtlas/FPP/SprinkleLaw.lean) and
[EndLaw](../ProofAtlas/FPP/EndLaw.lean) separate past, single edge and
future. Translation invariance makes the expected difference between the
two clipped endpoints equal to the probability that the larger is positive.
[TopLaw](../ProofAtlas/FPP/TopLaw.lean) and
[Sprinkling](../ProofAtlas/FPP/Sprinkling.lean) sum the layer gains to obtain

$$
\mathbb E_q R_n\ \ge\ \mathbb E_p R_n+
 n(q-p)\,\mathbb P_p(R_n>0).
$$

At contact the mean lower bound and $R_n\le n$ imply probability at
least one half for $n>0$. [ThresholdLip](../ProofAtlas/FPP/ThresholdLip.lean)
uses the upper bound at last contact to convert this gain into the
claimed Lipschitz estimate. [ThresholdAxis](../ProofAtlas/FPP/ThresholdAxis.lean)
handles the endpoint at speed one.
