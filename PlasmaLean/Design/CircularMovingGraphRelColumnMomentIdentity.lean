/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentAlgebra

/-! # Null and stationary current identities for prescribed fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column

open Mild.Pulse
variable {q m : Fin 6 → ℝ} {T ρ M N P δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {x₀ : Total} {f : ℝ → Total}
    (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)

variable
    (sf : Supported T f)
    {σ t : ℝ} {j : Fin 3} {χ : Space → ℝ}

include sf pm in
theorem stream_moment (l : Mode σ j) (c : ContDiff ℝ 1 χ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Pulse.moment (stream m q D H (probeW m q σ j t χ)) s (f s) =
      Pulse.moment (forceW m q D H σ j t χ) s (f s) +
      Pulse.moment (sideW m q σ j t χ) s (f s) -
      Pulse.moment (gradientW m q σ j t χ) s (f s) := by
  obtain ⟨C,cp,b⟩ := sf
  have g := moment_int (gradient_cont (q:=q) (j:=j) (σ:=σ) (t:=t) pm c) cp (b s hs)
  have a₁ := moment_int (force_cont (q:=q) (t:=t) pm l c D H) cp (b s hs)
  have a₂ := moment_int (side_cont (q:=q) (t:=t) pm l c) cp (b s hs)
  unfold Pulse.moment
  erw [← integral_add a₁ a₂, ← integral_sub (a₁.add a₂) g]
  apply integral_congr_ae
  filter_upwards with z
  simp only [eval,split_stream pm l c,mul_sub,mul_add,Pi.add_apply]

include r sf in
theorem current_identity (sg : Supported T (fun v => a.net h δ v (f v))) (l : Mode σ j)
    (c : ContDiff ℝ 1 χ) (ht : t ∈ Icc 0 T) :
    (∫ s in (0:ℝ)..t, Pulse.moment (gradientW m q σ j t χ) s (f s)) =
      Pulse.moment (probeW m q σ j t χ) 0 x₀ -
      Pulse.moment (probeW m q σ j t χ) t (f t) +
      (∫ s in (0:ℝ)..t, Pulse.moment (probeW m q σ j t χ) s (a.net h δ s (f s))) +
      (∫ s in (0:ℝ)..t, Pulse.moment (forceW m q D H σ j t χ) s (f s)) +
      ∫ s in (0:ℝ)..t, Pulse.moment (sideW m q σ j t χ) s (f s) := by
  have g := sf.integrable r.cont (gradient_cont (q:=q) (j:=j) (σ:=σ) (t:=t) pm c) ht
  have a₁ := sf.integrable r.cont (force_cont (q:=q) (t:=t) pm l c D H) ht
  have a₂ := sf.integrable r.cont (side_cont (q:=q) (t:=t) pm l c) ht
  have w := test_identity r sf sg (probe_smooth (q:=q) (t:=t) pm l c) ht
  have d : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_congr (fun s hs =>
      stream_moment (D:=D) (H:=H) (pm:=pm) (q:=q) (t:=t) sf l c (d hs)),
    intervalIntegral.integral_sub (a₁.add a₂) g, intervalIntegral.integral_add a₁ a₂] at w
  rw [w]
  ring

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
