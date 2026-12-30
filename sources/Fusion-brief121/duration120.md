# Polynomial growth from a weaker path integral

## 1. Slow growth in the coupled regular problem

Use exactly the smooth class and extending data of [bkm109](bkm109.md) §2, [rotation113](rotation113.md) §§1–3 and [duration119](duration119.md) §1. Keep the singular ordered reference collisions, fitted forward network including products, full Maxwell field with the smooth winding, moving rim, marks, delayed release, conducting volume and gravity. This is a regularity result on that class only. In particular the proof uses the direction of the reaction graph.

Time $s=ct$ is in metres. Use the same fixed unit scales, charged mobile counts $F_i$ in $u=p/(m_i c)$, $a=\sqrt{1+|u|^2}$, $m_j=\sum_i\int a^j F_i\,du$ and $Y_4=\max_i\|a^4F_i\|_\infty$. For any shorter interval $[0,b]$ of the fixed horizon let $U\ge1$ be the running unweighted phase peak, including stationary charged marks. Put
$$
 \begin{aligned}
 g&=1+\min(m_0^{.84},m_{-1/8}^{.88}),\\
 D&=1+\sup_{|\dot\xi|\le1}\int_0^b g(s,\xi(s))ds,\qquad
 \Lambda=DU^2 .
 \end{aligned}
$$
All absolutely continuous causal paths are used. We obtain
$$
                \sup_{s\le b}Y_4(s)\le C\Lambda^{405}.              \tag{1}
$$
The exponent is conservative. The constants may depend on the data and the fixed horizon but are independent of $b$ and evolved high norms. There are two gains over duration119. The second power has fallen from .96 to .88. For a bounded phase peak even logarithmic divergence of $D$ at a finite regular endpoint is too slow for breakdown.

There are two changes in the proof. Make the cost of transport in the high momentum tail inversely proportional to the entire path budget. On the retarded cones keep a distribution function for the energy with respect to the density-weighted measure. Only the logarithm of the pointwise field upper will enter the work.

## 2. Pay for the tail with the initial test radius

Keep the local radius $P$ of [barrier111](barrier111.md) §§3–5 and the path value $L$ of [path114](path114.md) §1, using the new $g$. Thus $P\ge P_0$, $0\le L\le D$ and $L$ increases by at least the integral of $g$ on every path. These are tests on the same gas. $P_0$ changes no physical data. Use $R=\sup_{s\le b,x}P$ and the weights $w_i=1+(a-k_iP)_+^{18}P^{-12}$ there.

While the weighted peak, including marks, is below $B_*\le P_0$, the split of path114 §2 gives, with $M=1+m_1$, $n=1+m_0$,
$$
 m_j\le C U g P^{j+.48}\quad(j=0,1),\qquad M\le C P n,\qquad
 n\le C U P^3 .                                                       \tag{2}
$$
In fact $3(1-q)+qd$ equals .48 or .47 for $(d,q)=(0,.84),(1/8,.88)$. Use $m_0^q\le C P^{dq}(1+m_{-d}^q)$ on the chosen branch. Tail integration beyond $2k_iP$ costs $CB_*P^{j-3}$.

Test the largest of
$$
                  e^{-C_0s-L/D} w_i F_i
$$
and its marked counterparts. Above twice the sum of $U$ and the initial weighted bound, a maximizing mobile velocity has $a>k_iP$. The bound at launch uses the fixed weight of order eighteen independently of $P_0$. As in [duration113](duration113.md) §2 the extra rate above fixed material and gravity costs is at most
$$
 C\left((m_{-1}+U)/a+m_0 P^{-2/3}+U P^{-1/3}\right)
        \le C U g P_0^{-.18}.
$$
This includes the gain using transfer to the second incident leg. The exponential is common to all partners at the event, capture and release point. The new $P_0=C_1\Lambda^6$ suffices to make the last rate below $g/(2D)$. Take $C_0$ above the fixed rates. The maximum argument excludes growth through the indicated level. Choose $B_*$ larger than twice that level times $\exp(C_0 S+1)$ for horizon $S$, hence $B_*\le C U$, increasing $C_1$ first to ensure $B_*\le P_0$. This closes first contact. The regularization of path114 applies before taking limits. In particular
$$
                   Y_4\le C U R^4 .
$$

## 3. The weighted measure on swept cones

For the smooth strictly timelike observer of duration119 §3 put
$$
 r=t-s,\quad y=\xi(t)+r\omega,\quad
 z=r\sqrt{1+\dot\xi(t)\cdot\omega},\quad
 d\mu=g(s,y)\,ds\,dt\,d\omega,\quad 0<s<t<b .
$$
Use $X=(E/c,B)$ and evaluate all integrands at $(s,y)$. The energy test by the remaining path value and the two cone integrations of duration119 §§2–3 use only positivity and the path upper. They give
$$
 \int d\mu +\int z^2(M+|X|^2)d\mu\le CD,\qquad
 \mu\{z<\delta\}\le CD\delta^{2/3}\quad(0<\delta\le1).
$$
The added one in $M$ uses bounded $z$. Split $M>l$ at $z=l^{-3/8}$. For $l\ge1$,
$$
             \mu\{M>l\}\le CD (l^{-1/4}+l^{-1}l^{3/4}).              \tag{3}
$$
This is where the singular set and energy are combined. Neither one is discarded to get a pointwise upper.

With $D_u=1+\omega\cdot u/a$ use
$$
 J=\sum_i\int F_i\left((aD_u)^{-1}+(a^2D_u^{3/2})^{-1}\right)du
       \le C\min(M,H),\qquad H=U R^2\log(2R).
$$
This uses (2), $B_*\le CU$ and angular integration in [field111](field111.md) §3. Take $R\ge2$. For every fixed $q>0$ other than $1/4$, integrating (3) gives
$$
               \int J^q d\mu\le C_q D\left(1+H^{(q-1/4)_+}\right).   \tag{4}
$$
Also
$$
 \frac n g\le C U^{.04} M^{.12},\qquad
 \frac J g\le C\left(R^{.84}J^{.16}+R^{.99}J^{.12}\right).           \tag{5}
$$
Indeed $n\le CU^{1/4}M^{3/4}$ by filling balls. For the second branch use $n^{9/8}\le(1+m_{-1/8})M^{1/8}$, so $n/g$ costs at most $C n^{.01}M^{.11}$ on that branch. For the last bound use $J\le C R n$ and $n\le C R^{1/8}(1+m_{-1/8})$ from the same interpolation.

## 4. The collision and force contributions

Use the projected representation of field111 §§1–3 as in duration119 (5). All powers of $U$ in this step are displayed. Suppress fixed factors. The perpendicular mobile costs are bounded by
$$
 \int \left(\frac J g+U z\frac{m_1}g+
            z\frac{m_0 J}g+z|X|\frac J g\right)d\mu .
$$
The first term uses the bounded observation projection factor. The near part of the singular pair kernel costs $CU m_1$ before multiplication by $z$. A bounded acceleration has the same estimate. Undifferentiated events can use $CU m_0$ without the projection at the ray step below.

The third term is bounded by Cauchy with $z\sqrt M$. By (4)–(5),
$$
 \int \frac{m_0^2 J^2}{g^2M}\,d\mu
   \le C U^{.08}\int J^{1.24}d\mu
   \le C D U^{.08} H^{.99}.
$$
Hence this cost is at most $CDU^{.535}R^{.99}\log^{.495}(2R)$. It keeps the singular projected estimate including the drift. Setting $J=M$ in advance would lose the high momentum power.

The first and fourth terms are bounded by Cauchy with $1$ and $z|X|$ respectively. Use
$$
            \int (J/g)^2 d\mu
      \le CD(R^{1.68}H^{.07}+R^{1.98}).
$$
Here the two exponents .32 and .24 in (4) lie on opposite sides of $1/4$. Thus these costs together are bounded by
$$
 CD\left((U\log(2R))^{.035} R^{.91}+R^{.99}\right).
$$
For the second term apply Cauchy with $z\sqrt M$ and use $m_1/g\le CU R^{1.48}$ from (2). This costs at most $CD U^{3/2} R^{.74}$. No need remains to integrate any unknown spatial supremum through time.

## 5. The material, field and radius

Here are the remaining powers in [charge111](charge111.md) and path114 §§5–6. On every ray or stationary path the charged count integral costs $A=C U D R^{.48}\ge1$. The stationary mark count and the ray integral of its absolute time derivative cost at most $CA$ by the bounded rates. The projected parallel terms including nuclear costs are bounded after integration by $CU A$. The mark first moments have peak at most $C A R$ and bounded spatial integral. Their weight $W_1$ from field111 (11) therefore costs at most $C(AR)^{1/3}$ by integrating levels.

The spatial square norm of the integrated absolute nonconductor charge costs $C\sqrt A$ by its bounded spatial integral. Thus the conductor charge has the same spatial square bound uniformly in time. The electric primitive has spatial sixth norm at most $C\sqrt A$ by div and curl. The fourth power integral of its time supremum costs at most $C A^{3/2}$ by field energy as in charge111 §2. Hence the conductor terms without a field remainder cost $CA$ using the stationary spatial kernel on the finite cone.

For the unprojected field put $V=1+|X|$. In path114 §6 the first term is now bounded by a fixed polynomial in $U,D,R$ by (2) and these same bounds, using $m_0\le CU R^3$ on one factor. The coefficient multiplying the integral of $g V$ on rays is at most $CU R^{1.48}$ by (2). Divide by $\exp(\lambda L)$ with $\lambda=C_2 U R^{1.48}$ sufficiently large. The ray integral with the ratio of weights costs at most $1/\lambda$ times the weighted supremum by path concatenation. Consequently
$$
           \log(2+\sup V)\le C U D R^{1.48}.
$$
Only its square root occurs from the truncated $W_3$ estimate of charge111 §3. Keeping the full field supremum here would spoil the polynomial conclusion.

Pass to all causal paths as in field111 §4. Combining the work estimates with $P_0$ gives
$$
 R\le C\left(\Lambda^6+\Lambda R^{.99}(1+\log(2R))^{.495}\right)
       \le C'\left(\Lambda^6+\Lambda R^{100/101}\right).
$$
Indeed $100/101>.99$. Thus $R\le C\Lambda^{101}$. Equation (1) follows from §2. Absorbing the logarithm this closely can give a very large constant. No horizon estimate here has been calibrated.

## 6. Necessary acceleration at a finite endpoint

For the signed score $\alpha$ of rotation113 (3), with all ties and the actual collision curvatures and nuclear gains, define
$$
 A_*(b)=\max_{v\le b}\int_0^v\alpha(s)ds,\qquad
 H_*(b)=D(b)\exp(2A_*(b)).
$$
Keep the zero prefix. By rotation113 (4), $U\le C\exp(A_*)$. Thus (1) is at most $C H_*^{405}$. At a finite maximal regular endpoint $b_*$ while the data extend, $H_*$ must diverge by bkm109. On shorter intervals $D,A_*$ are absolutely continuous with upper derivatives bounded by $C(1+Y_4)$ using the path increment bound and rotation113 (4). Hence $(\log H_*)'\le C H_*^{405}$ and
$$
                  b_*-b\ge c_0\, D(b)^{-405}\exp(-810 A_*(b)).       \tag{6}
$$
Integrate the derivative of $H_*^{-405}$ to obtain this. Equally one may use $\Lambda$ in place of $H_*$ with changed constants by the bound on the growth of the running peak. Divide by $c$ for seconds.

For example a possible endpoint with bounded signed prefixes is excluded even under $m_{-1/8}\le C(b_*-s)^{-1.139}$ uniformly in space, since $1.139\cdot .88-1=.00232<1/405$. More generally if $D=O((b_*-b)^{-\delta})$ and $A_*\le C+\eta\log(1/(b_*-b))$, breakdown requires $\delta+2\eta\ge1/405$ for nonnegative exponents. This permits different peak locations at every time. A bounded integral along each individual path with unbounded supremum would need a separate estimate.

This argument supplies no regularity for a different class by analogy. It gives no gain or loss sign, no size of the allowed physical errors and no closure of the causal control problem.

## 7. Retain each share of the cone energy

Here is a further continuation test on the same class. It includes a logarithmic case missed by the direct series in the [independent review](scratch/c120/critic.md) §§5–6. Use a smooth increasing weight $w\ge1$ on $[1,\infty)$ with
$$
          \sum_{k\ge0} w(2^k)^{-8/3}<\infty,\qquad
          g=1+\frac{m_0 w(M)}{M^{1/8}} .
$$
Compute $D,\mu,\Lambda$ anew with this $g$. Bounded $D$ and $U$ still suffice. One choice is $w(M)=\log^\beta(2+M)$ with $\beta>3/8$, in particular $\beta=1/2$. Another is
$$
   \log^{3/8}(2+M)\left(1+\log\log(2+M)\right)^{3/8+\epsilon},
                          \qquad \epsilon>0 .
$$
We first show the upper on $Y_4$ for **bounded** $\Lambda$. No upper on $w$ at infinity is needed for this implication. The criterion can be unhelpful for very rapidly increasing weights.

In §2 use $M\le C U P^4$ and $n/g\le C M^{1/8}$, so .48 becomes .5 and $P_0=C_1\Lambda^7$ suffices by the gap $2/3-.5=1/6$. In §§4–5 the near, charge and remainder terms now cost at most $C\Lambda R^{.75}$ using $A=CUDR^{.5}$ and the field logarithm bound $CUDR^{1.5}$. The energy bounds through (3) remain valid.

For $l=2^k$ let $S_k=\{l\le M<2l\}$ and write
$$
 \lambda_k=D^{-1}\int_{S_k}z^2M\,d\mu,\quad
 \sum_k\lambda_k\le C,\quad
 \mu(S_k)\le C D\,\lambda_k^{1/4} l^{-1/4}.
$$
For the last inequality split at $z=(\lambda_k/l)^{3/8}$, using the full measure bound if this exceeds one. The zero case follows by $z>0$ almost everywhere. On $M<R$ the integral of $(J/g)^2$ costs at most $CD R^{7/4}$. On $M\ge R$ use $J/g\le CR M^{1/8}/w(M)$ up to a constant when $m_0\ge1$. For $m_0<1$ use $J/g\le CR$ and (3). Thus for $k_0=\lfloor\log_2 R\rfloor$ the high part costs at most
$$
 CD R^2\left(R^{-1/4}+\sum_{k\ge k_0}\lambda_k^{1/4} w(2^k)^{-2}\right)
 \le CD R^2\left(R^{-1/4}+C\left(\sum_{k\ge k_0}w(2^k)^{-8/3}\right)^{3/4}\right).
$$
This is $o(DR^2)$ uniformly. Cauchy now gives $o(DR)$ for the first and field terms in §4.

## 8. Keep the angular integral local

The collision contribution needs a separate improvement. Writing $B_*=O(U)$ for the bound of §2, set $H_0=U R^2$. Then
$$
           J\le C\min\{M,H_0(1+\log_+(M/H_0))\}.                  \tag{7}
$$
Indeed write $u=u_\parallel\omega+u_\perp$. Since $a D_u=(1+|u_\perp|^2)/(a-u_\parallel)$, the kernel of $J$ is at most $C a/(1+|u_\perp|^2)$, also using $a^2 D_u\ge1/2$. At $a>C_3 R$ with $C_3>2\max k_i$, the bound $C U R^{12}a^{-18}$ costs at most $CU R^{-2}$ by integration with $a$. Below this cutoff split at $|u_\perp|^2=1+M/H_0$. Outside, the first moment costs at most $C H_0$. Inside, apply the unweighted phase bound and integrate first over the parallel interval of length at most $2C_3R$, then in the transverse disk. This yields (7).

On $M\le H_0$ we can use $J\le CM$ in the collision square. By (3), splitting at $\sqrt{H_0}$ and integrating levels,
$$
  \int_{M\le H_0}\frac{m_0^2 J^2}{g^2 M}d\mu
       \le C D\left(\sqrt{H_0}+H_0/w(\sqrt{H_0})^2\right).
$$
On $2^k H_0<M\le 2^{k+1}H_0$, $k\ge0$, (7) bounds the same integral by
$$
   C D H_0(1+k)^2\, 2^{-k}/w(H_0)^2.
$$
Here the square costs at most $J^2 M^{-3/4}/w(M)^2$ and the measure supplies the other quarter power. The sum and the low part give $o(DH_0)$. After Cauchy all terms together imply $R\le C\Lambda^7+o(\Lambda R)$ as $R\to\infty$, uniformly in the shorter interval. This proves the continuation assertion in §7.

For the pure logarithm the relative error is $O_\beta(\log^{3/8-\beta}(2+R))$ by the series tail in §7. Dividing the radius inequality by $R$ when the first term is below $R/2$ gives
$$
        \log(2+\sup_{s\le b}Y_4(s))\le C_\beta\Lambda^{1/(\beta-3/8)}.
$$
In the opposite case the polynomial upper on $R$ also suffices. This is weaker in growth than (1) and has a different path hypothesis. The argument leaves the pure power $\beta=3/8$ open.
