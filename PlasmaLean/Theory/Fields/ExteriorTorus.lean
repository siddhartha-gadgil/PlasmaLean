/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorRigidity
public import PlasmaLean.Theory.Contract.StellaratorContract
public import Mathlib.Analysis.ODE.Gronwall

/-!
# No rotational transform for a field with a rotation symmetry

If a vacuum field `B` on `D` satisfies `[K, B] = 0` and `K · B = 0` on `D` for a rotation field
`K x = a × (x − c)`, `a ≠ 0`, then every field torus of `B` in `D` (`IotaOnTorus`, about the
`z`-axis, with image in `D`) has rotational transform `ι = 0`
(`iota_eq_zero_of_rotation`). The line `c + ℝ a` may be tilted and far from the torus.

The proof (the argument of the exterior-rigidity paper, §[geometry]):
1. along each field line `X` of the torus, `κ = K(X)` satisfies `κ' = γ κ` with `γ` locally
   bounded, so by Grönwall `κ` keeps a fixed direction `n` and the line lies in the plane
   through `c` normal to `n`;
2. a curve visiting every azimuth at positive radius lies in no vertical plane, so `n_z ≠ 0` and
   `K_z ≠ 0` along every line;
3. `S = (a_y K_x − a_x K_y)/K_z` is constant along lines and affine in `z` with slope
   `(a_x² + a_y²)/K_z`; a line maximizing `S` on one section maximizes it on every section, and
   with `ι ≠ 0` it passes both directly above and directly below the reference curve, forcing
   `K_z` to take both signs along it.

Part of Q-40 (N-219).
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Contract

/-! ## Coordinates -/

theorem inner_coords (u v : Space) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem cross_coords' (u v : Space) :
    cross u v 0 = u 1 * v 2 - u 2 * v 1 ∧ cross u v 1 = u 2 * v 0 - u 0 * v 2 ∧
      cross u v 2 = u 0 * v 1 - u 1 * v 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cross, crossProduct]

theorem cylPoint_coords (R φ z : ℝ) :
    cylPoint R φ z 0 = R * cos φ ∧ cylPoint R φ z 1 = R * sin φ ∧ cylPoint R φ z 2 = z := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cylPoint]

theorem space_ext_coords {u v : Space} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i <;> assumption

/-- `k × (w × k) = ⟪k, k⟫ w − ⟪k, w⟫ k`. -/
theorem cross_cross_right' (k w : Space) :
    cross k (cross w k) = ⟪k, k⟫ • w - ⟪k, w⟫ • k := by
  rw [inner_coords k k, inner_coords k w]
  apply space_ext_coords <;>
    simp [cross, crossProduct] <;> ring

/-- Two vectors orthogonal to `k` have cross product parallel to `k`. -/
theorem cross_parallel {a b k : Space} (ha : ⟪a, k⟫ = 0) (hb : ⟪b, k⟫ = 0) :
    ⟪k, k⟫ • cross a b = ⟪k, cross a b⟫ • k := by
  have h0 : cross (cross a b) k = 0 := by
    have h : cross (cross a b) k = ⟪a, k⟫ • b - ⟪b, k⟫ • a := by
      apply space_ext_coords <;> simp [cross, crossProduct, inner_coords] <;> ring
    rw [h, ha, hb, zero_smul, zero_smul, sub_zero]
  have h := cross_cross_right' k (cross a b)
  rw [h0] at h
  have h' : cross k (0 : Space) = 0 := by
    apply space_ext_coords <;> simp [cross, crossProduct]
  rw [h'] at h
  exact (sub_eq_zero.mp h.symm)

theorem inner_cross_left_self (a y : Space) : ⟪a, cross a y⟫ = 0 := by
  rw [inner_coords]; simp [cross, crossProduct]; ring

theorem inner_cross_right_self (a y : Space) : ⟪y, cross a y⟫ = 0 := by
  rw [inner_coords]; simp [cross, crossProduct]; ring

/-! ## Vertical planes -/

/-- **A curve visiting every azimuth at positive radius lies in no vertical plane.** -/
theorem vertical_plane_absurd {r w : ℝ → ℝ} (hr : ∀ t, 0 < r t) {v p : Space} (hv2 : v 2 = 0)
    (hv : v ≠ 0) (h : ∀ t, ⟪v, cylPoint (r t) t (w t) - p⟫ = 0) : False := by
  have e : ∀ t, v 0 * (r t * cos t - p 0) + v 1 * (r t * sin t - p 1) = 0 := fun t => by
    have := h t
    rw [inner_coords] at this
    simp only [PiLp.sub_apply, (cylPoint_coords _ _ _).1, (cylPoint_coords _ _ _).2.1,
      hv2, zero_mul, add_zero] at this
    exact this
  have e0 := e 0
  have eπ := e π
  have e1 := e (π / 2)
  have e2 := e (-(π / 2))
  simp only [cos_zero, sin_zero, cos_pi, sin_pi, cos_pi_div_two, sin_pi_div_two, cos_neg,
    sin_neg] at e0 eπ e1 e2
  have h0 : v 0 = 0 := by
    have : v 0 * (r 0 + r π) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by linarith [hr 0, hr π])
  have h1 : v 1 = 0 := by
    have : v 1 * (r (π / 2) + r (-(π / 2))) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by linarith [hr (π / 2), hr (-(π / 2))])
  exact hv (space_ext_coords (by simp [h0]) (by simp [h1]) (by simp [hv2]))

/-! ## Grönwall -/

theorem eq_zero_of_abs_deriv_le_right {f f' L : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hL : Continuous L) (hb : ∀ t, |f' t| ≤ L t * |f t|) {t₀ : ℝ} (h0 : f t₀ = 0) {t : ℝ}
    (ht : t₀ ≤ t) : f t = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hL.continuousOn (s := Icc t₀ t))
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := f') (K := M)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
    h0 (fun s hs => ?_) t ⟨ht, le_rfl⟩
  have h1 := hb s
  have h2 : L s ≤ M := (le_abs_self _).trans (by simpa using hM s (Ico_subset_Icc_self hs))
  simp only [Real.norm_eq_abs]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- **Grönwall uniqueness in both time directions.** -/
theorem eq_zero_of_abs_deriv_le {f f' L : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hL : Continuous L) (hb : ∀ t, |f' t| ≤ L t * |f t|) {t₀ : ℝ} (h0 : f t₀ = 0) (t : ℝ) :
    f t = 0 := by
  rcases le_total t₀ t with ht | ht
  · exact eq_zero_of_abs_deriv_le_right hd hL hb h0 ht
  · have hd' : ∀ s, HasDerivAt (fun s => f (-s)) (-f' (-s)) s := fun s => by
      have h := (hd (-s)).comp s (hasDerivAt_neg s)
      rw [mul_neg_one] at h
      exact h
    have h := eq_zero_of_abs_deriv_le_right (f := fun s => f (-s)) hd'
      (hL.comp continuous_neg) (fun s => by simpa using hb (-s)) (t₀ := -t₀)
      (by simpa using h0) (t := -t) (by linarith)
    simpa using h

/-! ## Along one field line -/

/-- The rotation field `K x = a × (x − c)`. -/
def rotK (a c x : Space) : Space := cross a (x - c)

/-- `S = (a_y K_x − a_x K_y) / K_z`. -/
def slopeS (a c x : Space) : ℝ := (a 1 * rotK a c x 0 - a 0 * rotK a c x 1) / rotK a c x 2

theorem cross_cross_left' (a y : Space) : cross a (cross a y) = ⟪a, y⟫ • a - ⟪a, a⟫ • y := by
  rw [inner_coords a y, inner_coords a a]
  apply space_ext_coords <;> simp [cross, crossProduct] <;> ring

theorem cross_zero_right' (a : Space) : cross a 0 = 0 := by
  apply space_ext_coords <;> simp [cross, crossProduct]

theorem hasFDerivAt_rotK (a c y : Space) :
    HasFDerivAt (fun z => cross a (z - c)) (crossCLM a) y :=
  (crossCLM a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const c)

/-- `[K, B] = 0` at `y` gives `DB(y) K(y) = a × B(y)`. -/
theorem fderiv_rotK_of_bracket {B : Space → Space} {a c y : Space}
    (h : VectorField.lieBracket ℝ (fun z => cross a (z - c)) B y = 0) :
    fderiv ℝ B y (cross a (y - c)) = cross a (B y) := by
  rw [VectorField.lieBracket, (hasFDerivAt_rotK a c y).fderiv, crossCLM_apply] at h
  exact sub_eq_zero.mp h

/-- **A line parallel to `a` lies in a vertical plane.** -/
theorem exists_vertical_normal {a : Space} (ha : a ≠ 0) :
    ∃ v : Space, v 2 = 0 ∧ v ≠ 0 ∧ ∀ y, cross a y = 0 → ⟪v, y⟫ = 0 := by
  have hpar : ∀ v y, ⟪v, a⟫ = 0 → cross a y = 0 → ⟪v, y⟫ = 0 := fun v y hv hy => by
    have h := cross_cross_left' a y
    rw [hy, cross_zero_right'] at h
    have h2 : ⟪a, a⟫ • y = ⟪a, y⟫ • a := by rw [eq_comm, ← sub_eq_zero]; exact h.symm
    have h3 := congrArg (fun z => ⟪v, z⟫) h2
    simp only [inner_smul_right, hv, mul_zero] at h3
    have haa : ⟪a, a⟫ ≠ 0 := by rwa [Ne, inner_self_eq_zero]
    exact (mul_eq_zero.mp h3).resolve_left haa
  by_cases hax : a 0 = 0 ∧ a 1 = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, by simp, fun y hy => hpar _ y ?_ hy⟩
    rw [inner_coords]; simp [hax.1]
  · refine ⟨WithLp.toLp 2 ![a 1, -a 0, 0], by simp, fun h0 => hax ?_, fun y hy => hpar _ y ?_ hy⟩
    · have e0 := congrFun (congrArg WithLp.ofLp h0) 0
      have e1 := congrFun (congrArg WithLp.ofLp h0) 1
      exact ⟨by simpa using e1, by simpa using e0⟩
    · rw [inner_coords]; simp; ring

/-- **Along one field line**: if `X(t) = (r cos t, r sin t, w)` with `r > 0` is a field line of
`B` in `D` (parametrized by the toroidal angle), then `K_z ≠ 0` along it and `S` is constant. -/
theorem orbit_rot {D : Set Space} {B : Space → Space} (hB : VacuumField D B) {a c : Space}
    (ha : a ≠ 0)
    (hbr : ∀ x ∈ D, VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0)
    (hKB : ∀ x ∈ D, ⟪cross a (x - c), B x⟫ = 0) {r w : ℝ → ℝ} (hr : Continuous r)
    (hr0 : ∀ t, 0 < r t) (hD : ∀ t, cylPoint (r t) t (w t) ∈ D)
    (hX : ∀ t, ∃ d : ℝ, HasDerivAt (fun s => cylPoint (r s) s (w s))
      (d • B (cylPoint (r t) t (w t))) t) :
    (∀ t, rotK a c (cylPoint (r t) t (w t)) 2 ≠ 0) ∧
      ∀ t, slopeS a c (cylPoint (r t) t (w t)) = slopeS a c (cylPoint (r 0) 0 (w 0)) := by
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ → Space, X = fun s => cylPoint (r s) s (w s) := ⟨_, rfl⟩
  have hXt : ∀ t, X t = cylPoint (r t) t (w t) := fun t => by rw [hXdef]
  simp only [← hXt] at hD hX ⊢
  -- the speed along the line
  have hden : ∀ t d, HasDerivAt X (d • B (X t)) t →
      d * (B (X t) 1 * cos t - B (X t) 0 * sin t) = r t := by
    intro t d h
    have hc : ∀ i : Fin 3, HasDerivAt (fun s => X s i) (d * B (X t) i) t := fun i => by
      have h1 : HasDerivAt (fun s => X s i)
          ((EuclideanSpace.proj i : Space →L[ℝ] ℝ) (d • B (X t))) t :=
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
      exact h1.congr_deriv (by simp)
    have hg := ((hc 1).mul (hasDerivAt_cos t)).sub ((hc 0).mul (hasDerivAt_sin t))
    have hg0 : ((fun s => X s 1) * cos - (fun s => X s 0) * sin) = fun _ => (0 : ℝ) := by
      funext s
      simp only [Pi.sub_apply, Pi.mul_apply]
      rw [hXt, (cylPoint_coords _ _ _).1, (cylPoint_coords _ _ _).2.1]
      ring
    rw [hg0] at hg
    have h0 := hg.unique (hasDerivAt_const t 0)
    rw [hXt, (cylPoint_coords _ _ _).1, (cylPoint_coords _ _ _).2.1] at h0
    rw [hXt]
    linear_combination h0 + r t * sin_sq_add_cos_sq t
  obtain ⟨den, hdend⟩ : ∃ den : ℝ → ℝ,
      den = fun t => B (X t) 1 * cos t - B (X t) 0 * sin t := ⟨_, rfl⟩
  have hden0 : ∀ t, den t ≠ 0 := fun t h0 => by
    obtain ⟨d, hd⟩ := hX t
    have := hden t d hd
    rw [hdend] at h0
    simp only at h0
    rw [h0, mul_zero] at this
    exact (hr0 t).ne this
  obtain ⟨dfun, hdfun⟩ : ∃ dfun : ℝ → ℝ, dfun = fun t => r t / den t := ⟨_, rfl⟩
  have hXd : ∀ t, HasDerivAt X (dfun t • B (X t)) t := fun t => by
    obtain ⟨d, hd⟩ := hX t
    have h1 := hden t d hd
    have : d = dfun t := by
      rw [hdfun, eq_div_iff (hden0 t), hdend]
      exact h1
    rwa [← this]
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t => (hXd t).continuousAt
  have hBX : Continuous fun t => B (X t) :=
    hB.contDiffOn.continuousOn.comp_continuous hXc hD
  have hdenc : Continuous den := by
    rw [hdend]
    have h1 : Continuous fun t => B (X t) 1 :=
      (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp hBX
    have h0 : Continuous fun t => B (X t) 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp hBX
    exact (h1.mul continuous_cos).sub (h0.mul continuous_sin)
  have hdc : Continuous dfun := by
    rw [hdfun]; exact hr.div hdenc hden0
  have hDBc : Continuous fun t => fderiv ℝ B (X t) :=
    (hB.contDiffOn.continuousOn_fderiv_of_isOpen hB.isOpen (by norm_num)).comp_continuous
      hXc hD
  obtain ⟨Lf, hLf⟩ : ∃ Lf : ℝ → ℝ, Lf = fun t => |dfun t| * ‖fderiv ℝ B (X t)‖ := ⟨_, rfl⟩
  have hLc : Continuous Lf := by rw [hLf]; fun_prop
  -- `κ = K(X)` and its derivative
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ → Space, κ = fun t => cross a (X t - c) := ⟨_, rfl⟩
  have hκ : ∀ t, HasDerivAt κ (dfun t • cross a (B (X t))) t := fun t => by
    have h : HasDerivAt (fun t => cross a (X t - c)) (crossCLM a (dfun t • B (X t))) t :=
      (crossCLM a).hasFDerivAt.comp_hasDerivAt t ((hXd t).sub_const c)
    rw [hκd]
    exact h.congr_deriv (by rw [map_smul, crossCLM_apply])
  have hbrX : ∀ t, fderiv ℝ B (X t) (κ t) = cross a (B (X t)) := fun t => by
    rw [hκd]; exact fderiv_rotK_of_bracket (hbr _ (hD t))
  -- the bound `|u · κ'| ≤ L |u · κ|`
  have hbound : ∀ u t, |⟪u, dfun t • cross a (B (X t))⟫| ≤ Lf t * |⟪u, κ t⟫| := by
    intro u t
    by_cases hk : κ t = 0
    · have : cross a (B (X t)) = 0 := by rw [← hbrX, hk, map_zero]
      rw [this, smul_zero, inner_zero_right, abs_zero]
      exact mul_nonneg (by rw [hLf]; positivity) (abs_nonneg _)
    have hak : ⟪a, κ t⟫ = 0 := by rw [hκd]; exact inner_cross_left_self _ _
    have hbk : ⟪B (X t), κ t⟫ = 0 := by
      rw [real_inner_comm, hκd]; exact hKB _ (hD t)
    have hpar := cross_parallel hak hbk
    have hkk : ⟪κ t, κ t⟫ ≠ 0 := by rwa [Ne, inner_self_eq_zero]
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = dfun t * ⟪κ t, cross a (B (X t))⟫ / ⟪κ t, κ t⟫ := ⟨_, rfl⟩
    have hκ' : dfun t • cross a (B (X t)) = γ • κ t := by
      have h2 : cross a (B (X t)) = (⟪κ t, cross a (B (X t))⟫ / ⟪κ t, κ t⟫) • κ t := by
        rw [div_eq_inv_mul, mul_smul, ← hpar, smul_smul, inv_mul_cancel₀ hkk, one_smul]
      rw [h2, smul_smul, hγ]; ring_nf
    have hγL : |γ| ≤ Lf t := by
      have hn : 0 < ‖κ t‖ := norm_pos_iff.mpr hk
      have h3 : |γ| * ‖κ t‖ ≤ Lf t * ‖κ t‖ := by
        calc |γ| * ‖κ t‖ = ‖γ • κ t‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = ‖dfun t • fderiv ℝ B (X t) (κ t)‖ := by rw [hbrX, hκ']
          _ = |dfun t| * ‖fderiv ℝ B (X t) (κ t)‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |dfun t| * (‖fderiv ℝ B (X t)‖ * ‖κ t‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ B (X t)).le_opNorm _) (abs_nonneg _)
          _ = Lf t * ‖κ t‖ := by rw [hLf]; ring
      exact le_of_mul_le_mul_right h3 hn
    rw [hκ', inner_smul_right, abs_mul]
    exact mul_le_mul_of_nonneg_right hγL (abs_nonneg _)
  -- Grönwall: `u · κ` vanishes once ⇒ always
  have hzero : ∀ u t₀, ⟪u, κ t₀⟫ = 0 → ∀ t, ⟪u, κ t⟫ = 0 := by
    intro u t₀ h0
    refine eq_zero_of_abs_deriv_le (f := fun t => ⟪u, κ t⟫)
      (f' := fun t => ⟪u, dfun t • cross a (B (X t))⟫) (L := Lf) (fun t => ?_) hLc
      (hbound u) h0
    have h1 : HasDerivAt (fun t => ⟪u, κ t⟫) (innerSL ℝ u (dfun t • cross a (B (X t)))) t :=
      (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t (hκ t)
    exact h1.congr_deriv (by rw [innerSL_apply_apply])
  -- `κ` never vanishes
  have hκne : ∀ t, κ t ≠ 0 := by
    intro t₁ h1
    have hall : ∀ t, κ t = 0 := fun t => by
      have := hzero (κ t) t₁ (by rw [h1, inner_zero_right]) t
      rwa [inner_self_eq_zero] at this
    obtain ⟨v, hv2, hv, hvy⟩ := exists_vertical_normal ha
    refine vertical_plane_absurd hr0 (w := w) (p := c) hv2 hv fun t => ?_
    rw [← hXt]
    exact hvy _ (by rw [← hall t, hκd])
  -- `κ` keeps the direction `n = κ 0`
  obtain ⟨n, hn⟩ : ∃ n, n = κ 0 := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by rw [hn]; exact hκne 0
  have hnn : ⟪n, n⟫ ≠ 0 := by rwa [Ne, inner_self_eq_zero]
  have hdir : ∀ t, κ t = (⟪n, κ t⟫ / ⟪n, n⟫) • n := by
    intro t
    obtain ⟨u, hu⟩ : ∃ u, u = κ t - (⟪n, κ t⟫ / ⟪n, n⟫) • n := ⟨_, rfl⟩
    have hun : ⟪u, n⟫ = 0 := by
      rw [hu, inner_sub_left, inner_smul_left, real_inner_comm]
      simp only [conj_trivial]
      field_simp
      ring
    have huk : ⟪u, κ t⟫ = 0 := hzero u 0 (by rw [← hn]; exact hun) t
    have huu : ⟪u, u⟫ = 0 := by
      nth_rewrite 2 [hu]
      rw [inner_sub_right, inner_smul_right, huk, hun, mul_zero, sub_zero]
    rw [inner_self_eq_zero, hu, sub_eq_zero] at huu
    exact huu
  have hlam : ∀ t, ⟪n, κ t⟫ / ⟪n, n⟫ ≠ 0 := fun t h0 => hκne t (by rw [hdir t, h0, zero_smul])
  -- the plane through `c` normal to `n`; it is not vertical
  have hplane : ∀ t, ⟪n, cylPoint (r t) t (w t) - c⟫ = 0 := by
    intro t
    have h1 : ⟪κ t, X t - c⟫ = 0 := by
      rw [hκd, real_inner_comm]; exact inner_cross_right_self _ _
    rw [hdir t, inner_smul_left] at h1
    simp only [conj_trivial] at h1
    rw [← hXt]
    exact (mul_eq_zero.mp h1).resolve_left (hlam t)
  have hn2 : n 2 ≠ 0 := fun h2 => vertical_plane_absurd hr0 h2 hn0 hplane
  have hκ2 : ∀ t, κ t 2 = ⟪n, κ t⟫ / ⟪n, n⟫ * n 2 := fun t => by
    conv_lhs => rw [hdir t]
    simp
  have hrotK : ∀ t, rotK a c (X t) = κ t := fun t => by rw [hκd]; rfl
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [hrotK, hκ2]
    exact mul_ne_zero (hlam t) hn2
  · rw [slopeS, slopeS, hrotK, hrotK, ← hn, hdir t]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have h1 : ⟪n, κ t⟫ ≠ 0 := fun h0 => hlam t (by rw [h0, zero_div])
    field_simp

/-! ## The extremal field line -/

/-- `K_z`, which depends only on `(x, y)`. -/
def kz (a c x : Space) : ℝ := a 0 * (x 1 - c 1) - a 1 * (x 0 - c 0)

/-- The numerator of `S`, affine in `z` with slope `a_x² + a_y²`. -/
def numS (a c x : Space) : ℝ :=
  (a 0 ^ 2 + a 1 ^ 2) * (x 2 - c 2) - a 2 * (a 0 * (x 0 - c 0) + a 1 * (x 1 - c 1))

theorem rotK_two (a c x : Space) : rotK a c x 2 = kz a c x := by
  simp [rotK, kz, cross, crossProduct]

theorem slopeS_eq (a c x : Space) : slopeS a c x = numS a c x / kz a c x := by
  rw [slopeS, ← rotK_two]
  congr 1
  simp [rotK, numS, cross, crossProduct]
  ring

/-- **Comparing `S` at two points on one vertical line.** -/
theorem kz_sign {a c P Q : Space} (ha : a 0 ^ 2 + a 1 ^ 2 ≠ 0) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1)
    (h2 : P 2 ≠ Q 2) (hk : kz a c P ≠ 0) (hS : slopeS a c Q ≤ slopeS a c P) :
    0 < kz a c P * (P 2 - Q 2) := by
  have hkQ : kz a c Q = kz a c P := by simp only [kz, h0, h1]
  rw [slopeS_eq, slopeS_eq, hkQ] at hS
  have hd : numS a c P - numS a c Q = (a 0 ^ 2 + a 1 ^ 2) * (P 2 - Q 2) := by
    simp only [numS, h0, h1]; ring
  have hk2 : 0 < kz a c P ^ 2 := by positivity
  have hpos : 0 < a 0 ^ 2 + a 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm ha)
  have h3 : 0 ≤ (numS a c P - numS a c Q) * kz a c P := by
    have : 0 ≤ numS a c P / kz a c P - numS a c Q / kz a c P := sub_nonneg.mpr hS
    rw [← sub_div] at this
    have h4 := mul_nonneg this hk2.le
    rwa [div_mul_eq_mul_div, pow_two, ← mul_assoc, mul_div_assoc, div_self hk, mul_one] at h4
  rw [hd] at h3
  have h5 : 0 ≤ (a 0 ^ 2 + a 1 ^ 2) * (kz a c P * (P 2 - Q 2)) := by
    linarith [h3, show (a 0 ^ 2 + a 1 ^ 2) * (P 2 - Q 2) * kz a c P =
      (a 0 ^ 2 + a 1 ^ 2) * (kz a c P * (P 2 - Q 2)) by ring]
  have h6 : 0 ≤ kz a c P * (P 2 - Q 2) := by
    by_contra hn
    have := lt_of_not_ge hn
    nlinarith
  rcases h6.lt_or_eq with h7 | h7
  · exact h7
  · exfalso
    rcases mul_eq_zero.mp h7.symm with h8 | h8
    · exact hk h8
    · exact h2 (sub_eq_zero.mp h8)

theorem kz_cyl (a c : Space) (ρ φ ζ : ℝ) :
    kz a c (cylPoint ρ φ ζ) = a 0 * (ρ * sin φ - c 1) - a 1 * (ρ * cos φ - c 0) := by
  simp [kz, (cylPoint_coords _ _ _).1, (cylPoint_coords _ _ _).2.1]

theorem numS_cyl (a c : Space) (ρ φ ζ : ℝ) :
    numS a c (cylPoint ρ φ ζ) = (a 0 ^ 2 + a 1 ^ 2) * (ζ - c 2) -
      a 2 * (a 0 * (ρ * cos φ - c 0) + a 1 * (ρ * sin φ - c 1)) := by
  simp [numS, (cylPoint_coords _ _ _).1, (cylPoint_coords _ _ _).2.1,
    (cylPoint_coords _ _ _).2.2]

/-- A continuous function within bounded distance of `θ₀ + t ι`, `ι ≠ 0`, takes every value. -/
theorem exists_eq_of_near_linear {h : ℝ → ℝ} (hc : Continuous h) {θ₀ ι M : ℝ} (hι : ι ≠ 0)
    (hM : ∀ t, |h t - (θ₀ + t * ι)| ≤ M) (v : ℝ) : ∃ t, h t = v := by
  set tp := (v - θ₀ + M + 1) / ι
  set tm := (v - θ₀ - M - 1) / ι
  have ep : θ₀ + tp * ι = v + M + 1 := by simp only [tp]; field_simp; ring
  have em : θ₀ + tm * ι = v - M - 1 := by simp only [tm]; field_simp; ring
  have hp : v < h tp := by have := (abs_le.mp (hM tp)).1; linarith
  have hm : h tm < v := by have := (abs_le.mp (hM tm)).2; linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := tm) (b := tp) hc.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨hm.le, hp.le⟩))
  exact ⟨t, ht⟩

/-- A continuous `2π`-periodic function attains its maximum. -/
theorem exists_max_periodic {g : ℝ → ℝ} (hg : Continuous g) (hp : ∀ θ, g (θ + 2 * π) = g θ) :
    ∃ θ₀, ∀ θ, g θ ≤ g θ₀ := by
  obtain ⟨θ₀, -, hθ₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr two_pi_pos.le)
    (hg.continuousOn (s := Icc 0 (2 * π)))
  refine ⟨θ₀, fun θ => ?_⟩
  obtain ⟨θ', hθ', e⟩ := Function.Periodic.exists_mem_Ico₀ (c := 2 * π) hp two_pi_pos θ
  rw [e]
  exact hθ₀ (Ico_subset_Icc_self hθ')

/-! ## The theorem -/

/-- The field lines of a field torus, parametrized by the toroidal angle. -/
theorem orbit_hasDerivAt {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (hF : FieldTorus B R z ι) (θ t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun s => cylPoint (R (θ + s * ι) s) s (z (θ + s * ι) s))
      (d • B (cylPoint (R (θ + t * ι) t) t (z (θ + t * ι) t))) t := by
  obtain ⟨d, hd⟩ := hF.flow (θ + t * ι) t
  refine ⟨d, ?_⟩
  have h1 := HasDerivAt.comp_sub_const t t (by rwa [sub_self])
    (f := fun s => cylPoint (R (θ + t * ι + s * ι) (t + s)) (t + s)
      (z (θ + t * ι + s * ι) (t + s)))
  have e : ∀ s, θ + t * ι + (s - t) * ι = θ + s * ι := fun s => by ring
  simp only [e, add_sub_cancel] at h1
  exact h1

/-- **A rotation symmetry forbids rotational transform.** If `[K, B] = 0` and `K · B = 0` on `D`
for `K x = a × (x − c)`, `a ≠ 0`, then every field torus of `B` in `D` has `ι = 0`. -/
theorem iota_eq_zero_of_rotation {D : Set Space} {B : Space → Space} (hB : VacuumField D B)
    {a c : Space} (ha : a ≠ 0)
    (hbr : ∀ x ∈ D, VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0)
    (hKB : ∀ x ∈ D, ⟪cross a (x - c), B x⟫ = 0) {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (hT : IotaOnTorus B R z ι) (hFD : ∀ θ φ, cylPoint (R θ φ) φ (z θ φ) ∈ D) : ι = 0 := by
  obtain ⟨hF, R₀, z₀, Θ, hP⟩ := hT
  -- each field line of the torus
  have horb : ∀ θ, (∀ t, rotK a c (cylPoint (R (θ + t * ι) t) t (z (θ + t * ι) t)) 2 ≠ 0) ∧
      ∀ t, slopeS a c (cylPoint (R (θ + t * ι) t) t (z (θ + t * ι) t)) =
        slopeS a c (cylPoint (R θ 0) 0 (z θ 0)) := by
    intro θ
    have hc : Continuous fun t : ℝ => (θ + t * ι, t) := by fun_prop
    have h := orbit_rot hB ha hbr hKB (r := fun t => R (θ + t * ι) t)
      (w := fun t => z (θ + t * ι) t) (hF.continuous_R.comp hc) (fun t => hF.R_pos _ _)
      (fun t => hFD _ _) (fun t => ?_)
    · simpa using h
    exact orbit_hasDerivAt hF θ t
  -- the torus points
  have hpt : ∀ θ φ, cylPoint (R θ φ) φ (z θ φ) =
      cylPoint (R (θ - φ * ι + φ * ι) φ) φ (z (θ - φ * ι + φ * ι) φ) := fun θ φ => by
    rw [sub_add_cancel]
  have hKz : ∀ θ φ, kz a c (cylPoint (R θ φ) φ (z θ φ)) ≠ 0 := fun θ φ => by
    rw [← rotK_two, hpt]; exact (horb _).1 φ
  have hSφ : ∀ θ φ, slopeS a c (cylPoint (R θ φ) φ (z θ φ)) =
      slopeS a c (cylPoint (R (θ - φ * ι) 0) 0 (z (θ - φ * ι) 0)) := fun θ φ => by
    rw [hpt]; exact (horb _).2 φ
  have ha2 : a 0 ^ 2 + a 1 ^ 2 ≠ 0 := by
    intro h0
    have h0' : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have h1' : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    exact hKz 0 0 (by simp [kz, h0', h1'])
  -- the extremal line
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun θ => slopeS a c (cylPoint (R θ 0) 0 (z θ 0)) :=
    ⟨_, rfl⟩
  have hgc : Continuous g := by
    have hR' : Continuous fun θ => R θ 0 :=
      hF.continuous_R.comp (continuous_id.prodMk continuous_const)
    have hz' : Continuous fun θ => z θ 0 :=
      hF.continuous_z.comp (continuous_id.prodMk continuous_const)
    have e : g = fun θ => numS a c (cylPoint (R θ 0) 0 (z θ 0)) /
        kz a c (cylPoint (R θ 0) 0 (z θ 0)) := by
      rw [hg]; funext θ; rw [slopeS_eq]
    rw [e]
    refine Continuous.div ?_ ?_ fun θ => hKz θ 0
    · simp only [numS_cyl]; fun_prop
    · simp only [kz_cyl]; fun_prop
  have hgp : ∀ θ, g (θ + 2 * π) = g θ := fun θ => by
    rw [hg]; simp only [hF.per_θ_R, hF.per_θ_z]
  obtain ⟨θ₀, hθ₀⟩ := exists_max_periodic hgc hgp
  have hmax : ∀ t θ', slopeS a c (cylPoint (R θ' t) t (z θ' t)) ≤
      slopeS a c (cylPoint (R (θ₀ + t * ι) t) t (z (θ₀ + t * ι) t)) := fun t θ' => by
    rw [hSφ, (horb θ₀).2 t]
    have := hθ₀ (θ' - t * ι)
    rwa [hg] at this
  -- the lifted angle along the extremal line
  by_contra hι
  obtain ⟨M, hM⟩ := bound_of_doubly_periodic (f := fun p : ℝ × ℝ => Θ p.1 p.2 - p.1)
    (hP.continuous.sub continuous_fst)
    (fun θ φ => by simp only [hP.wind_θ]; ring) (fun θ φ => by simp only [hP.wind_φ])
  have hlin : Continuous fun t : ℝ => (θ₀ + t * ι, t) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_id
  have hhc : Continuous fun t => Θ (θ₀ + t * ι) t := hP.continuous.comp hlin
  have hnear : ∀ t, |Θ (θ₀ + t * ι) t - (θ₀ + t * ι)| ≤ M := fun t => hM (θ₀ + t * ι, t)
  -- at a point directly above or below the reference curve, the sign of `K_z`
  have hside : ∀ t v, Θ (θ₀ + t * ι) t = v → cos v = 0 →
      0 < kz a c (cylPoint (R (θ₀ + t * ι) t) t (z (θ₀ + t * ι) t)) * sin v := by
    intro t v hv hcos
    have hsec : Continuous fun s => Θ s t :=
      hP.continuous.comp (continuous_id.prodMk continuous_const)
    have hw := hP.wind_θ (θ₀ + t * ι) t
    have hmem : v + π ∈ Set.uIcc (Θ (θ₀ + t * ι) t) (Θ (θ₀ + t * ι + 2 * π) t) :=
      Set.mem_uIcc.mpr (Or.inl ⟨by rw [hv]; linarith [pi_pos], by rw [hw, hv]; linarith [pi_pos]⟩)
    obtain ⟨θ'', -, hθ''⟩ := intermediate_value_uIcc (a := θ₀ + t * ι)
      (b := θ₀ + t * ι + 2 * π) hsec.continuousOn hmem
    obtain ⟨ρ, hρ, hR1, hz1⟩ := hP.polar (θ₀ + t * ι) t
    obtain ⟨ρ', hρ', hR2, hz2⟩ := hP.polar θ'' t
    simp only at hθ''
    rw [hv, hcos, mul_zero] at hR1
    rw [hθ'', cos_add_pi, hcos, neg_zero, mul_zero] at hR2
    rw [hv] at hz1
    rw [hθ'', sin_add_pi] at hz2
    have hsin : sin v = 1 ∨ sin v = -1 := by
      have := sin_sq_add_cos_sq v
      rw [hcos] at this
      have h2 : (sin v - 1) * (sin v + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · left; linarith
      · right; linarith
    have hRR : R θ'' t = R (θ₀ + t * ι) t := by linarith
    have h := kz_sign (a := a) (c := c) (P := cylPoint (R (θ₀ + t * ι) t) t (z (θ₀ + t * ι) t))
      (Q := cylPoint (R θ'' t) t (z θ'' t)) ha2
      (by simp [(cylPoint_coords _ _ _).1, hRR]) (by simp [(cylPoint_coords _ _ _).2.1, hRR])
      (by
        simp only [(cylPoint_coords _ _ _).2.2]
        rcases hsin with hs | hs <;> rw [hs] at hz1 hz2 <;> nlinarith)
      (hKz _ _) (hmax t θ'')
    simp only [(cylPoint_coords _ _ _).2.2] at h
    rcases hsin with hs | hs
    · rw [hs, mul_one]
      rw [hs] at hz1 hz2
      have : 0 < z (θ₀ + t * ι) t - z θ'' t := by nlinarith
      exact pos_of_mul_pos_left h this.le
    · rw [hs] at hz1 hz2 ⊢
      have : z (θ₀ + t * ι) t - z θ'' t < 0 := by nlinarith
      nlinarith
  obtain ⟨t₁, ht₁⟩ := exists_eq_of_near_linear hhc hι hnear (π / 2)
  obtain ⟨t₂, ht₂⟩ := exists_eq_of_near_linear hhc hι hnear (-(π / 2))
  have h1 := hside t₁ _ ht₁ cos_pi_div_two
  have h2 := hside t₂ _ ht₂ (by rw [cos_neg, cos_pi_div_two])
  rw [sin_pi_div_two, mul_one] at h1
  rw [sin_neg, sin_pi_div_two, mul_neg_one, neg_pos] at h2
  -- `K_z` changes sign along the line
  have hkc : Continuous fun t => kz a c (cylPoint (R (θ₀ + t * ι) t) t (z (θ₀ + t * ι) t)) := by
    have hR' : Continuous fun t => R (θ₀ + t * ι) t := hF.continuous_R.comp hlin
    simp only [kz_cyl]
    exact (continuous_const.mul ((hR'.mul continuous_sin).sub continuous_const)).sub
      (continuous_const.mul ((hR'.mul continuous_cos).sub continuous_const))
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := t₂) (b := t₁) hkc.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨h2.le, h1.le⟩))
  exact hKz _ _ ht

/-! ## Composition with the exterior theorem -/

open PlasmaLean.Fields.QSRank

/-- **A field torus in `D` makes `B` nonzero arbitrarily far out**, by analyticity. -/
theorem ne_far_of_fieldTorus {D : Set Space} {B : Space → Space} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R₁ : ℝ} (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hF : FieldTorus B R z ι)
    (hFD : ∀ θ φ, cylPoint (R θ φ) φ (z θ φ) ∈ D) (ρ : ℝ) :
    ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0 := by
  by_contra hcon
  have h0 : ∀ x : Space, max ρ R₁ < ‖x‖ → B x = 0 := fun x hx => by
    by_contra hne
    exact hcon ⟨x, (le_max_left _ _).trans_lt hx, hne⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : Space, max ρ R₁ < ‖x₁‖ := NormedSpace.exists_lt_norm ℝ Space _
  have hev : B =ᶠ[𝓝 x₁] 0 := Filter.eventually_of_mem
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hx₁) fun y hy => h0 y hy
  have hall : ∀ y ∈ D, B y = 0 := fun y hy =>
    hB.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD
      (hext ((le_max_right _ _).trans_lt hx₁)) hev hy
  -- the field line through `θ = 0` would be constant
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Space,
      X = fun s => cylPoint (R (0 + s * ι) s) s (z (0 + s * ι) s) := ⟨_, rfl⟩
  have hd : ∀ t, HasDerivAt X 0 t := fun t => by
    obtain ⟨d, h⟩ := orbit_hasDerivAt hF 0 t
    rw [hall _ (hFD _ _), smul_zero] at h
    rw [hX]; exact h
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 0 π
  have h1 := congrArg (fun v : Space => v 0) hc
  simp only [hX, (cylPoint_coords _ _ _).1, cos_zero, cos_pi] at h1
  linarith [hF.R_pos (0 + 0 * ι) 0, hF.R_pos (0 + π * ι) π]

/-- **No rotational transform, given the pole test** (rank form): an exterior vacuum field with
`R(B) = 0` on `D` has `ι = 0` on every field torus in `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_iota_zero_of_rank_of_poleTest
    (hP : PoleTest) {D : Set Space} {B : Space → Space} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hrank : ∀ x ∈ D, rankForm B x = 0) {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (hT : IotaOnTorus B R z ι) (hFD : ∀ θ φ, cylPoint (R θ φ) φ (z θ φ) ∈ D) : ι = 0 := by
  obtain ⟨c, a, ha, h⟩ := hB.exterior_rigidity_of_rank_of_poleTest hP hD hR hext hdec
    (ne_far_of_fieldTorus hB hD hext hT.1 hFD) hrank
  exact iota_eq_zero_of_rotation hB ha (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) hT hFD

/-- **No rotational transform, given the pole test**: an exterior vacuum field that is weakly
quasisymmetric on a nonempty open subset of `D` has `ι = 0` on every field torus in `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_iota_zero_of_poleTest (hP : PoleTest)
    {D T : Set Space} {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ)) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x)
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hι : IotaOnTorus B R z ι)
    (hFD : ∀ θ φ, cylPoint (R θ φ) φ (z θ φ) ∈ D) : ι = 0 :=
  hB.exterior_iota_zero_of_rank_of_poleTest hP hD hR hext hdec
    (hB.rankForm_eq_zero_of_weakQS hD hTD hT hx₀ h hψ) hι hFD

/-- **Rank rigidity, given the pole test**: if `R(B)` vanishes on a nonempty open subset of `D`,
then `[K, B] = 0` and `K · B = 0` on `D` for a rotation field `K`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_rigidity_of_poleTest (hP : PoleTest)
    {D U : Set Space} {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hU : IsOpen U) (hUD : U ⊆ D)
    {x₀ : Space} (hx₀ : x₀ ∈ U) (hU0 : ∀ x ∈ U, rankForm B x = 0) :
    ∃ c a : Space, a ≠ 0 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧
        ⟪cross a (x - c), B x⟫ = 0 := by
  have hev : rankForm B =ᶠ[𝓝 x₀] 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hx₀) fun y hy => hU0 y hy
  have hrank : ∀ x ∈ D, rankForm B x = 0 := fun x hx =>
    (analyticOnNhd_rankForm hB.analyticOnNhd).eqOn_zero_of_preconnected_of_eventuallyEq_zero hD
      (hUD hx₀) hev hx
  exact hB.exterior_rigidity_of_rank_of_poleTest hP hD hR hext hdec hne hrank

/-- **Density of the obstruction, given the pole test**: if an exterior vacuum field has a field
torus in `D` with `ι ≠ 0`, then `{x ∈ D | R(B)(x) ≠ 0}` is open and dense in `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_dense_of_poleTest (hP : PoleTest)
    {D : Set Space} {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hT : IotaOnTorus B R z ι)
    (hFD : ∀ θ φ, cylPoint (R θ φ) φ (z θ φ) ∈ D) (hι : ι ≠ 0) :
    IsOpen {x | x ∈ D ∧ rankForm B x ≠ 0} ∧ D ⊆ closure {x | x ∈ D ∧ rankForm B x ≠ 0} := by
  have hcont : ContinuousOn (rankForm B) D :=
    (analyticOnNhd_rankForm hB.analyticOnNhd).continuousOn
  refine ⟨hcont.isOpen_inter_preimage hB.isOpen isOpen_ne, fun x hx => ?_⟩
  rw [_root_.mem_closure_iff]
  intro O hO hxO
  by_contra hcon
  have hU0 : ∀ y ∈ O ∩ D, rankForm B y = 0 := fun y hy => by
    by_contra hy0
    exact hcon ⟨y, hy.1, hy.2, hy0⟩
  obtain ⟨c, a, ha, h⟩ := hB.rank_rigidity_of_poleTest hP hD hR hext hdec
    (ne_far_of_fieldTorus hB hD hext hT.1 hFD) (hO.inter hB.isOpen) inter_subset_right
    ⟨hxO, hx⟩ hU0
  exact hι (iota_eq_zero_of_rotation hB ha (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)
    hT hFD)

end PlasmaLean.Fields.PoleJet
