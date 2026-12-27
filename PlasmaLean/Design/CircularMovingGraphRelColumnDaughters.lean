/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDaughtersSource

/-! # Classical laboratory daughter profiles from the common loss and birth process -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
open Kernel Kernel.Local

variable {b t : ℝ} {F : ℝ → Space → ℝ}

variable {a : Preparation} {c N : ℝ} {z : Zone a c N}
    (D : PacketPath 10 z.deuterons) (T : PacketPath 10 z.tritons)
    {out : Space × Space → Direction → Space} (A : ProductChart out)

/-- The inventory is a compact smooth radial packet and has the prescribed
pointwise source on the entire open pulse. -/
theorem daughter_packet {μ : ℝ → Measure Space} {m : ℝ}
    (rot : ∀ t ∈ Icc (0:ℝ) 10, RotationLaw (μ t) m)
    (o : Channel out) (mo : Measurable (drawn a.θ out)) (pb : 0 ≤ b)
    (eq : μ = population a.ht c (0.01*N) z.u z.v (drawn a.θ out) b) :
    ∃ P : PacketPath 10 μ, (∀ t ∈ Icc (0:ℝ) 10, P.f t = daughter b (daughters D T A) t) ∧
      ∀ t ∈ Ioo (0:ℝ) 10, ∀ x, HasDerivAt (fun s => P.f s x)
        (daughters D T A t x - b * P.f t x) t := by
  let g := daughter b (daughters D T A)
  have s : ContDiff ℝ 1 (Function.uncurry g) := daughter_smooth b (daughters_smooth D T A)
  have tests (t : ℝ) (ht : t ∈ Icc 0 10) (f : Space → ℝ)
      (cf : Continuous f) (sf : HasCompactSupport f) :
      (∫ x, g t x * f x) = ∫ x, f x ∂μ t := by
    rw [eq]
    exact daughter_law D T A o mo pb ht cf sf
  have support (t : ℝ) (x : Space) (hx : x ∉ A.outputBox) : g t x = 0 :=
    daughter_off b (daughters_support D T A) hx
  have radial (t : ℝ) (ht : t ∈ Icc 0 10) :
      ∀ x y, ‖x‖ = ‖y‖ → g t x = g t y :=
    radial_of_rotation (rot t ht) (s.continuous.comp (continuous_const.prodMk continuous_id))
      (HasCompactSupport.intro A.outputBox_compact (support t)) (tests t ht)
  obtain ⟨F,cF,kF,rF,eF⟩ := extend_ten s A.outputBox_compact support radial
  have j (t : ℝ) (ht : t ∈ Icc 0 10) (f : Space → ℝ)
      (cf : Continuous f) (sf : HasCompactSupport f) :
      (∫ x, F t x * f x) = ∫ x, f x ∂μ t := by
    rw [eF t ht]
    exact tests t ht f cf sf
  let P := PacketPath.of_tests F cF kF rF (fun t ht => (rot t ht).finite) j
  refine ⟨P,eF,?_⟩
  intro t ht x
  change HasDerivAt (fun s => F s x) (daughters D T A t x - b * F t x) t
  rw [eF t (Ioo_subset_Icc_self ht)]
  apply (daughter_deriv b t (daughters_smooth D T A).continuous x).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with w hw
  exact congrFun (eF w hw) x

theorem helium_packet :
    ∃ P : PacketPath 10 z.helium,
      (∀ t ∈ Icc (0:ℝ) 10, P.f t = daughter 3 (daughters D T heliumChart) t) ∧
      ∀ t ∈ Ioo (0:ℝ) 10, ∀ x, HasDerivAt (fun s => P.f s x)
        (heliumChart.source c (0.01*N) (D.f t) (T.f t) x - 3 * P.f t x) t :=
  daughter_packet D T heliumChart (fun _ h => (z.product_rotation h).1)
    channels.1 (outAlpha_measurable _) (by norm_num) rfl

theorem neutron_packet :
    ∃ P : PacketPath 10 z.neutral,
      (∀ t ∈ Icc (0:ℝ) 10, P.f t = daughter 0 (daughters D T neutronChart) t) ∧
      ∀ t ∈ Ioo (0:ℝ) 10, ∀ x, HasDerivAt (fun s => P.f s x)
        (neutronChart.source c (0.01*N) (D.f t) (T.f t) x) t := by
  have h := daughter_packet (μ:=z.neutral) D T neutronChart
    (fun _ h => (z.product_rotation h).2) channels.2 (outNeutron_measurable _) (b:=0) le_rfl rfl
  simpa only [zero_mul,sub_zero,daughters] using h

def heliumPath := (helium_packet D T).choose
def neutronPath := (neutron_packet D T).choose

theorem heliumPath_deriv (ht : t ∈ Ioo (0:ℝ) 10) (x : Space) :
    HasDerivAt (fun s => (heliumPath D T).f s x)
      (heliumChart.source c (0.01*N) (D.f t) (T.f t) x - 3 * (heliumPath D T).f t x) t :=
  (helium_packet D T).choose_spec.2 t ht x

theorem neutronPath_deriv (ht : t ∈ Ioo (0:ℝ) 10) (x : Space) :
    HasDerivAt (fun s => (neutronPath D T).f s x)
      (neutronChart.source c (0.01*N) (D.f t) (T.f t) x) t :=
  (neutron_packet D T).choose_spec.2 t ht x

@[simp] theorem heliumPath_zero : (heliumPath D T).f 0 = 0 := by
  rw [heliumPath,(helium_packet D T).choose_spec.1 _ (by norm_num)]
  ext x
  simp [daughter]

@[simp] theorem neutronPath_zero : (neutronPath D T).f 0 = 0 := by
  rw [neutronPath,(neutron_packet D T).choose_spec.1 _ (by norm_num)]
  ext x
  simp [daughter]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
