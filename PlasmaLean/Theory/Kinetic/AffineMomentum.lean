/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.Noether

/-!
# Local obstructions to a particle momentum affine in velocity

The full Newton–Lorentz derivative separates into the Killing equation, the
magnetic flux condition of Noether.lean, and the electric condition. A
nondegenerate stationary point of a preserved scalar fixes its infinitesimal
generator. Three noncollinear fixed points exclude a Euclidean rigid symmetry.
-/
public section
noncomputable section
namespace PlasmaLean.Kinetic
open PlasmaLean.Fields WithLp
open scoped RealInnerProductSpace Topology

/-- The derivative at a single launch. Only the orbit equations at this time enter. -/
theorem affineMomentum_hasDerivAt {m q t : ℝ} {E B K : Space → Space}
    {ψ : Space → ℝ} {x v : ℝ → Space} {a G : Space} {D : Space →L[ℝ] Space}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t)
    (hforce : m • a = q • (E (x t) + cross (v t) (B (x t))))
    (hK : HasFDerivAt K D (x t)) (hψ : HasFDerivAt ψ (innerSL ℝ G) (x t)) :
    HasDerivAt (noetherMomentum m q K ψ x v)
      (m * ⟪D (v t), v t⟫ + q * (⟪K (x t), E (x t)⟫ +
        ⟪K (x t), cross (v t) (B (x t))⟫ + ⟪G, v t⟫)) t := by
  have hKv : HasDerivAt (fun s => K (x s)) (D (v t)) t := hK.comp_hasDerivAt t hx
  have hp : HasDerivAt (fun s => ψ (x s)) ⟪G, v t⟫ t := hψ.comp_hasDerivAt t hx
  have ha : m * ⟪K (x t), a⟫ =
      q * (⟪K (x t), E (x t)⟫ + ⟪K (x t), cross (v t) (B (x t))⟫) := by
    rw [← inner_smul_right, hforce, inner_smul_right, inner_add_right]
  change HasDerivAt (fun s => m * ⟪K (x s), v s⟫ + q * ψ (x s)) _ t
  convert ((hKv.inner ℝ hv).const_mul m).add (hp.const_mul q) using 1
  linarith

/-- Testing the derivative for all velocities recovers the three separate conditions. -/
theorem affineMomentum_jet_iff {m q : ℝ} (hm : m ≠ 0) (hq : q ≠ 0)
    (D : Space →L[ℝ] Space) (K G E B : Space) :
    (∀ v : Space, m * ⟪D v, v⟫ +
      q * (⟪K, E⟫ + ⟪K, cross v B⟫ + ⟪G, v⟫) = 0) ↔
    (∀ v, ⟪D v, v⟫ = 0) ∧ (∀ v, ⟪K, cross v B⟫ = -⟪G, v⟫) ∧ ⟪K, E⟫ = 0 := by
  constructor
  · intro h
    have hE : ⟪K, E⟫ = 0 := by simpa [← crossBilinear_apply, hq] using h 0
    have hneg (v : Space) := h (-v)
    simp only [map_neg, inner_neg_right, inner_neg_left, neg_neg, hE,
      ← crossBilinear_apply, neg_apply, zero_add] at hneg
    refine ⟨fun v => ?_, fun v => ?_, hE⟩
    · apply (mul_eq_zero.mp ?_).resolve_left hm
      have hp := h v
      rw [hE, zero_add, ← crossBilinear_apply] at hp
      linarith [hneg v]
    · have hsum : q * (⟪K, cross v B⟫ + ⟪G, v⟫) = 0 := by
        have hp := h v
        rw [hE, zero_add, ← crossBilinear_apply] at hp
        rw [← crossBilinear_apply]
        linarith [hneg v]
      linarith [(mul_eq_zero.mp hsum).resolve_left hq]
  · rintro ⟨hD, hB, hE⟩ v
    simp [hD, hB, hE]

/-- For a purely magnetic field, testing every direction at one positive speed
already forces the full Killing and flux conditions. -/
theorem affineMomentum_speedSphere_iff {m q s : ℝ} (hm : m ≠ 0) (hq : q ≠ 0)
    (hs : 0 < s) (D : Space →L[ℝ] Space) (K G B : Space) :
    (∀ v : Space, ‖v‖ = s → m * ⟪D v, v⟫ +
      q * (⟪K, cross v B⟫ + ⟪G, v⟫) = 0) ↔
    (∀ v, ⟪D v, v⟫ = 0) ∧ (∀ v, ⟪K, cross v B⟫ = -⟪G, v⟫) := by
  constructor
  · intro h
    have hall : ∀ v : Space, m * ⟪D v, v⟫ +
        q * (⟪K, (0 : Space)⟫ + ⟪K, cross v B⟫ + ⟪G, v⟫) = 0 := by
      intro v
      by_cases hv : v = 0
      · simp [hv, ← crossBilinear_apply]
      let c := s / ‖v‖
      have hc : 0 < c := div_pos hs (norm_pos_iff.mpr hv)
      have hsv : ‖c • v‖ = s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
      have hp := h (c • v) hsv
      have hn := h ((-c) • v) (by simpa only [neg_smul, norm_neg] using hsv)
      simp only [← crossBilinear_apply, map_smul, smul_apply,
        real_inner_smul_left, real_inner_smul_right] at hp hn
      have hquad : c ^ 2 * (m * ⟪D v, v⟫) = 0 := by linarith only [hp, hn]
      have hlin : c * (q * (⟪K, crossBilinear v B⟫ + ⟪G, v⟫)) = 0 := by
        linarith only [hp, hn]
      simp only [inner_zero_right, zero_add, ← crossBilinear_apply]
      rw [(mul_eq_zero.mp hquad).resolve_left (pow_ne_zero _ hc.ne'),
        (mul_eq_zero.mp hlin).resolve_left hc.ne', zero_add]
    obtain ⟨hD, hB, _⟩ := (affineMomentum_jet_iff hm hq D K G 0 B).mp hall
    exact ⟨hD, hB⟩
  · rintro ⟨hD, hB⟩ v _
    simp [hD, hB]

/-- Commutation with a field transports its derivative along a Killing generator.
The directional derivative of squared field strength then vanishes. -/
theorem affineMomentum_strength_stationary {K B : Space} {DK DB : Space →L[ℝ] Space}
    (hskew : ∀ v, ⟪DK v, v⟫ = 0) (hcommute : DB K = DK B) :
    2 * ⟪DB K, B⟫ = 0 := by simp [hcommute, hskew]

/-- At a critical point, an invertible Hessian forces a local symmetry generator
to vanish. Here g is the gradient and L its derivative. -/
theorem affineMomentum_zero_at_morse {g K : Space → Space} {x : Space}
    {L A : Space →L[ℝ] Space} (hg : HasFDerivAt g L x) (hK : HasFDerivAt K A x)
    (hcrit : g x = 0) (hreg : Function.Surjective L)
    (hinv : (fun y => ⟪g y, K y⟫) =ᶠ[𝓝 x] fun _ => (0 : ℝ)) : K x = 0 := by
  have hz := (hg.inner ℝ hK).unique
    ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hinv)
  obtain ⟨u, hu⟩ := hreg (K x)
  have hd := congrArg (fun M : Space →L[ℝ] ℝ => M u) hz
  simpa [fderivInnerCLM_apply, hcrit, hu] using hd

private theorem parallel_of_cross_eq_zero {u v : Space} (hu : u ≠ 0)
    (hp : cross u v = 0) : ∃ t : ℝ, t • ofLp u = ofLp v := by
  have hn : ofLp u ≠ 0 := fun hz => hu (by simpa using congrArg (toLp 2) hz)
  have hz : crossProduct (ofLp u) (ofLp v) = 0 := congrArg ofLp hp
  have hdep : ¬LinearIndependent ℝ ![ofLp u, ofLp v] :=
    fun h => (crossProduct_ne_zero_iff_linearIndependent.mpr h) hz
  simpa [LinearIndependent.pair_iff' hn] using hdep

/-- A translation plus a rotation fixing three noncollinear points is identically zero. -/
theorem affineMomentum_rigid_zero_of_three {a ω p₁ p₂ p₃ : Space}
    (h₁ : a + cross ω p₁ = 0) (h₂ : a + cross ω p₂ = 0) (h₃ : a + cross ω p₃ = 0)
    (htri : cross (p₂ - p₁) (p₃ - p₁) ≠ 0) : ω = 0 ∧ a = 0 := by
  have fixed {p : Space} (h : a + cross ω p = 0) : cross ω (p - p₁) = 0 := by
    rw [← crossBilinear_apply, map_sub, sub_eq_zero, crossBilinear_apply, crossBilinear_apply]
    exact add_left_cancel (h.trans h₁.symm)
  have hω : ω = 0 := by
    by_contra hω
    obtain ⟨s, hs⟩ := parallel_of_cross_eq_zero hω (fixed h₂)
    obtain ⟨t, ht⟩ := parallel_of_cross_eq_zero hω (fixed h₃)
    apply htri
    simp [cross, ← hs, ← ht, cross_self]
  exact ⟨hω, by simpa [hω, ← crossBilinear_apply] using h₁⟩

/-- The derivative of a vacuum field at a positive stationary field strength
on a rotation axis must vanish. Axes are chosen with the field along the
third coordinate. Curl, divergence, criticality and rotation equivariance
give the four hypotheses, respectively. -/
theorem affineMomentum_vacuum_axis_derivative_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hcurl : A.IsSymm) (hdiv : A.trace = 0) (hcrit : ∀ i, A i 2 = 0)
    (hrot : A * !![0, -1, 0; 1, 0, 0; 0, 0, 0] = !![0, -1, 0; 1, 0, 0; 0, 0, 0] * A) :
    A = 0 := by
  have h₀ := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hrot
  have h₁ := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hrot
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h₀ h₁
  simp [Matrix.trace, Fin.sum_univ_three, hcrit] at hdiv
  have h01 : A 0 1 = 0 := by linarith [hcurl.apply 0 1]
  have h00 : A 0 0 = 0 := by linarith
  have h11 : A 1 1 = 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h00, h11, h01, hcrit, hcurl.apply 0 1, hcurl.apply 0 2, hcurl.apply 1 2]

end PlasmaLean.Kinetic
