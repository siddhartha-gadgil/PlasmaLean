/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularScaledImage
public import PlasmaLean.Theory.Circular.SmoothDivision

/-! # Smooth phase remainder for the rescaled return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Filter Topology

private theorem atan_factor :
    ∃ a : ℝ → ℝ, (∀ n : ℕ, ContDiffAt ℝ n a 0) ∧ a 0 = 1 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), arctan s = s * a s := by
  let f := fun p : ℝ × ℝ => arctan p.1
  have h (n : ℕ) : ContDiffAt ℝ n f (0,0) := contDiffAt_fst.arctan
  obtain ⟨c,e⟩ := divide_first h
  let g := fun s : ℝ => (s,(0:ℝ))
  have cg : Continuous g := by unfold g; fun_prop
  refine ⟨fun s => divideFirst f (g s),fun n => (c n).comp (f := g) (0:ℝ)
    (show ContDiffAt ℝ n g 0 by unfold g; fun_prop),?_,?_⟩
  · have d : fderiv ℝ f (0,0) (1,0) = 1 := by
      have l : HasDerivAt g (1,0) 0 :=
        (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (0:ℝ))
      have d := ((h 1).differentiableAt (by norm_num)).hasFDerivAt
      have he := (d.comp_hasDerivAt (f := g) 0 l).unique (hasDerivAt_arctan 0)
      simpa using he
    simp [divideFirst,g,d]
  · filter_upwards [(cg.tendsto 0).eventually e] with s hs
    simpa [f,g,smul_eq_mul] using hs

/-- The signed angle has its first nonzero possible term at order two.
The remainder is smooth across scale zero off the axis. -/
theorem rescaled_phase (A B τ : ℝ) (_ha : 0 < A) (_hb : 0 < B)
    (R : ℝ × Plane → Plane) (hr : ∀ z, ∀ n : ℕ, ContDiffAt ℝ n R (0,z)) :
    ∃ Q : ℝ × Plane → ℝ, ∀ z, 0 < energy A B (monodromy z) →
      (∀ n : ℕ, ContDiffAt ℝ n Q (0,z)) ∧ ∀ᶠ p in 𝓝 ((0:ℝ),z),
        angle A B (monodromy p.2) (scaledImage A B τ R p) =
          p.1^2 * (τ * energy A B p.2) + p.1^3 * Q p := by
  obtain ⟨a,ca,a0,ea⟩ := atan_factor
  let X := fun p : ℝ × Plane => monodromy p.2
  let D := fun p => ellipseDot A B (X p) (scaledImage A B τ R p)
  let M := fun p => (τ * energy A B p.2 * ellipseDot A B (X p) (X p) +
    p.1 * ((X p).2 * (R p).1 - (X p).1 * (R p).2)) / D p
  let S := fun p : ℝ × Plane => p.1^2 * M p
  let F := fun p => M p * a (S p)
  refine ⟨divideFirst F,?_⟩
  intro z hz
  have d0 (y : Plane) : D (0,y) = ellipseDot A B (monodromy y) (monodromy y) := by
    simp [D,scaledImage,X]
  have dz : D (0,z) ≠ 0 := by rw [d0]; unfold energy at hz; linarith
  have cx (n : ℕ) : ContDiffAt ℝ n X (0,z) := by
    unfold X monodromy Rotation.X Rotation.Y Rotation.u Rotation.v
    fun_prop
  have cd (n : ℕ) : ContDiffAt ℝ n D (0,z) := by
    have cy : ContDiffAt ℝ n (scaledImage A B τ R) (0,z) := by
      change ContDiffAt ℝ n (fun p => X p + p.1^2 •
        ((τ * energy A B p.2) • tangentMap A B (X p)) + p.1^3 • R p) (0,z)
      have c := hr z n
      have k := cx n
      unfold tangentMap energy ellipseDot
      fun_prop
    unfold D ellipseDot
    have k := cx n
    fun_prop
  have cm (n : ℕ) : ContDiffAt ℝ n M (0,z) := by
    apply ContDiffAt.div _ (cd n) dz
    have c := hr z n
    have k := cx n
    unfold energy ellipseDot
    fun_prop
  have cs (n : ℕ) : ContDiffAt ℝ n S (0,z) := (contDiffAt_fst.pow 2).mul (cm n)
  have sz : S (0,z) = 0 := by simp [S]
  have cf (n : ℕ) : ContDiffAt ℝ n F (0,z) :=
    (cm n).mul ((show ContDiffAt ℝ n a (S (0,z)) by rw [sz]; exact ca n).comp _ (cs n))
  obtain ⟨cq,eq⟩ := divide_first cf
  refine ⟨cq,?_⟩
  have e : ∀ᶠ p in 𝓝 ((0:ℝ),z), D (0,p.2) ≠ 0 :=
    ((cd 1).continuousAt.comp (f := fun p : ℝ × Plane => ((0:ℝ),p.2))
      (x := (0,z)) (by fun_prop)).eventually (eventually_ne_nhds dz)
  have t : Tendsto S (𝓝 (0,z)) (𝓝 0) := by
    simpa only [sz] using (cs 1).continuousAt.tendsto
  filter_upwards [eq,e,t.eventually ea] with p he hn ha
  have f0 : F (0,p.2) = τ * energy A B p.2 := by
    rw [d0] at hn
    simp [F,S,M,X,d0,a0,mul_div_cancel_right₀ _ hn]
  have angle_eq : angle A B (monodromy p.2) (scaledImage A B τ R p) = arctan (S p) := by
    unfold angle S M D
    congr 1
    rw [← mul_div_assoc]
    congr 1
    simp only [scaledImage,X,tangentMap,ellipseDot,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [angle_eq,ha]
  rw [f0] at he
  change p.1^2 * M p * a (S p) = _
  rw [mul_assoc,show M p * a (S p) = τ * energy A B p.2 + p.1 * divideFirst F p by
    exact sub_eq_iff_eq_add'.mp he]
  ring

end PlasmaLean.Circular.Construction.Flow
