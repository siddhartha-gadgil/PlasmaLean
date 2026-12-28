/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbLaunch

/-! # Nonzero angular perturbations on any occupied patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open PlanarCap Kernel.Local.Reaction

variable {D I O : Set Space} {δ Λ : ℝ} {α : Kernel.Preparation} {κ : ℝ}
    {X : Kernel.Zone α κ 1} {Y : Kernel.Zone α κ 0.9}
    {w : Total}

theorem cubic_ae : ∀ᵐ p : Space, cubic p ≠ 0 := by
  have h (i : Fin 3) : ∀ᵐ p : Space, p i ≠ 0 := by
    simpa using PlanarCap.nonzero_ae (EuclideanSpace.single i 1) 0 (by simp)
  filter_upwards [h 0,h 1,h 2] with p i j k
  have n : p ≠ 0 := by rintro rfl; exact i rfl
  exact div_ne_zero (mul_ne_zero (mul_ne_zero i j) k) (pow_ne_zero _ (norm_ne_zero_iff.mpr n))

/-- A constant radial amplitude on a measurable spatial patch.
All species see the same angular multiplier. -/
def Profile.localized (m : MeasurableSet D) (d : 0 ≤ δ) : Profile D δ := by
  classical
  refine harmonic (fun z => if z.1 ∈ D then δ else 0)
    (Measurable.ite (measurable_fst m) measurable_const measurable_const) ?_ ?_
  · intro z
    split <;> simp [abs_of_nonneg d,d]
  intro z h
  rw [ite_eq_right h]

theorem Profile.localized_weight (m : MeasurableSet D) (d : 0 ≤ δ)
    {x : Space} (hx : x ∈ D) (i : Fin 6) (p : Space) :
    (localized m d).weight (x,i,p) = δ*cubic p := by
  simp [localized,harmonic,hx]

theorem Profile.localized_changes (m : MeasurableSet D) (d : 0 < δ)
    {x : Space} (hx : x ∈ D) (hi : x ∈ I) (X : Kernel.Zone α κ 1)
    (Y : Kernel.Zone α κ 0.9) (O : Set Space)
    {i : Fin 6} (ci : i ∈ ({0,1,2} : Set (Fin 6))) :
    ¬ ((fun p => (localized m d.le).apply (particles X Y 1 I O) (x,i,p))
      =ᵐ[volume] fun p => particles X Y 1 I O (x,i,p)) := by
  intro h
  have e : ∀ᵐ p, distribution X 1 (i,p) = 0 := by
    filter_upwards [h,cubic_ae] with p hp nz
    simp only [apply,localized_weight m d.le hx,particles,hi,ite_true,add_mul,one_mul,
      add_eq_left] at hp
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero d.ne' nz)
  have t := dist_eval X 1 i (fun _ => 1) measurable_const
  rw [integral_eq_zero_of_ae (e.mono fun p h => by simp [h]),integral_const,
    smul_eq_mul,congrFun (initial_counts X) i] at t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ci
  rcases ci with rfl|rfl|rfl <;> norm_num at t

/-- The modulated launch is genuinely distinct in phase L¹ whenever the
chosen spatial patch has positive overlap with the inner cell. -/
theorem Profile.localized_ne (m : MeasurableSet D) (d : 0 < δ) (b : δ ≤ 1)
    (h : Agrees X Y I O 1 Λ w) (v : 0 < volume (D ∩ Dilation.back Λ ⁻¹' I)) :
    (localized m d.le).modulate b w ≠ w := by
  intro f
  have e := (localized m d.le).rep b h
  rw [f] at e
  have eq := Measure.ae_ae_of_ae_prod (e.symm.trans (datum_ae h))
  apply v.ne'
  refine measure_mono_null ?_ (ae_iff.mp eq)
  intro x hx j
  have a : ∀ᵐ y ∂Species.μ, (localized m d.le).apply (datum X Y I O Λ) (x,y) =
      datum X Y I O Λ (x,y) := j
  exact localized_changes m d hx.1 hx.2 X Y (Dilation.back Λ ⁻¹' O) (i:=0) (by simp)
    (species_ae a 0)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
