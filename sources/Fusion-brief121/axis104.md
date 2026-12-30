# A closed magnetic axis under paired changes of turn shape

## 1. A cancellation that survives contour changes

Use the first perturbation class of [geometry104](geometry104.md) and the entire current box. Group the twelve radii at each nonplanar lateral position into six consecutive pairs. Move their two centrelines by opposite smooth displacements $\pm\delta(t)$, $|\delta|\le d=.00014$ m. Respect both derivative bounds. Each pair and each planar curve can vary independently. Add the rigid translation last. This gives 70 times the previous independent displacement radius on these paired modes only.

Use the straight homotopies of geometry103 §8, evaluated anywhere in the .008 m tube about $\hat x$ before rigid translation. The two partners have equal currents. At equal parameter the radii differ by .024 m and nominal tangent difference is at most $.024\sqrt{1+.102^2}$. Through the homotopies their distance is below .0243, their tangent difference below .031 and each speed below 1.41. All source distances exceed .84, including the segments joining partners. Indeed nominally the lower bound is $.868-.00163-.012-.008=.84637$ and the squared distance along a chord at fraction $z$ is the linear interpolation of squared endpoint distances less $z(1-z)$ times the squared chord length.

Weight each turn parameter by $|\mu_* I|/(4\pi)$, using both members. The fourth inverse moment is below 2.8 even for the segment averages counting both orientations. Starting with 2.52 from geometry103 §7, inflate by
$$
 1.0012(1-d/.846)^{-4}
      (1-.0243^2/(4\cdot .84^2))^{-2}.
$$
Use convexity of inverse squared applied to the interpolated squared distance. For total mass below 41 the corresponding third moment is below $M=(41\cdot 2.8^3)^{1/4}$. Use $2.8/.84$ at order five.

## 2. Apply the surface kernel before taking magnitudes

The swept dipole formula for one pair uses the difference of $A_i(V_i\times\delta)$ with $V_i$ the deformed parameter tangents and $A_i$ the Newtonian Hessians. Subtract by pairing the difference of Hessians with the mean tangent and the mean Hessian with the difference of tangents. The Hessian and its first two derivative bounds are $2D^{-3},6D^{-4},24D^{-5}$ respectively. Integrate the Hessian difference along the joining chord. Both terms cost half the count with both orientations. Thus the changes of field and sectional derivative cost at most
$$
 \begin{aligned}
 &d(3(.0243)(1.41)(2.8)+.031 M),\\
 &d(12(.0243)(1.41)(2.8)/.84+3(.031)(2.8)).
 \end{aligned}
$$
For planar turns at distance above 1.96, the mass is below .00227 and speed below 2.2. Their separate costs are at most $.00227(2.2)d$ times $2/1.96^3$ and $6/1.96^4$. Including both groups take .00007 T and .00025 T/m before the common permeability adjustment. No derivative estimate on a spatial grid enters this subtraction.

## 3. The actual nonlinear return

In geometry103 §§9–10 evaluate $E_0,E_1$ with those two new costs. For $h_0$ replace $E_0$ in the original formula. For $h_1$ add the new $1.27 E_1/.73$ to the previous .00863, conservatively retaining the old error there. Leave $h_2=20.36$ unchanged since this term concerns only the undeformed curves. With $a=.0049$ the [arithmetic](kinetic104/peak104.py) gives
$$
 h_0<.000977,\qquad h_1<.00985,\qquad
 3.74(h_0+a h_1+h_2 a^2/2)<.00475,\quad h_1+h_2 a<.111.
$$
The same periodic contraction yields a regular elliptic axis with laboratory lift strictly between .207 and .430 and axis field below 2.62 T. Its lift is unchanged by the final 5 mm translation through an isotopy transverse to the meridians. The bare jackets still avoid the .82 m tube about the radius-five circle since $.868-.00163-.01132-.005-d>.849$.

These changes enlarge an axis tolerance that is insufficient on its own for the prescribed disturbances. The result gives no control of independent common displacement of the two partners at this larger radius, of the field on plasma-loaded histories or of wall or terminal response. The same radial smoothing leaves the undeformed external field of the two hot launches in construction103 unchanged.
