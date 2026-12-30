/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureRadial

/-! # Sharp core, annular and exterior comparison on the same vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}


/-- The two radial reference histories with the original spatial jumps. -/
def sharpCells (x : Zone v.a c 1) (y : Zone v.a c 0.9) (Λ t : ℝ) (z : Space) :=
  if z ∈ expand Λ (Mollifier.inside v) then (inventory x).cell t else
  if z ∈ expand Λ (outsideRegion v) then (inventory y).cell t else 0

def Compared (U : ℝ → Space → Cell) (x : Zone v.a c 1) (y : Zone v.a c 0.9) (Λ B : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 10, Integrable (fun z => ‖U t z - sharpCells x y Λ t z‖) ∧
    (∫ z, ‖U t z - sharpCells x y Λ t z‖) ≤ B

theorem split_total {I O A : Set Space} (i : MeasurableSet I) (o : MeasurableSet O)
    (ma : MeasurableSet A) (j : I ⊆ O) (k : O ⊆ A) {f : Space → ℝ} (zero : ∀ z ∉ A, f z = 0)
    (a : IntegrableOn f I) (b : IntegrableOn f (O \ I)) (c : IntegrableOn f (A \ O)) :
    Integrable f ∧ (∫ z, f z) =
      (∫ z in I, f z) + (∫ z in O \ I, f z) + ∫ z in A \ O, f z := by
  have u : IntegrableOn f O := by simpa only [sdiff_union_of_subset j] using b.union a
  have t : IntegrableOn f A := by simpa only [sdiff_union_of_subset k] using c.union u

  constructor
  · have h : A.indicator f = f := by
      ext z
      by_cases hz : z ∈ A
      · exact indicator_of_mem hz _
      rw [indicator_of_notMem hz,zero z hz]
    exact h ▸ (integrable_indicator_iff ma).mpr t
  have a₁ := setIntegral_union (disjoint_sdiff_left) i b a
  have a₂ := setIntegral_union (disjoint_sdiff_left) o c u
  rw [sdiff_union_of_subset j] at a₁
  rw [sdiff_union_of_subset k] at a₂
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero,a₂,a₁]
  ring

theorem integrate_three {I O A : Set Space} (i : MeasurableSet I) (o : MeasurableSet O)
    (ma : MeasurableSet A) (j : I ⊆ O) (k : O ⊆ A)
    {f g h : Space → ℝ} {a b c : ℝ}
    (x : IntegrableOn f I ∧ (∫ z in I, f z) ≤ a)
    (y : IntegrableOn g (O \ I) ∧ (∫ z in O \ I, g z) ≤ b)
    (r : IntegrableOn h (A \ O) ∧ (∫ z in A \ O, h z) ≤ c)
    (zero : ∀ z ∉ A, h z = 0) :
    let F := fun z => if z ∈ I then f z else if z ∈ O then g z else h z
    Integrable F ∧ (∫ z, F z) ≤ a+b+c := by
  intro F
  have u : F =ᵐ[volume.restrict I] f :=
    (ae_restrict_mem i).mono fun z m => by simp [F,m]
  have v : F =ᵐ[volume.restrict (O \ I)] g :=
    (ae_restrict_mem (o.diff i)).mono fun z m => by simp [F,m.1,m.2]
  have w : F =ᵐ[volume.restrict (A \ O)] h :=
    (ae_restrict_mem (ma.diff o)).mono fun z m => by simp [F,m.2,mt (@j z) m.2]
  have off (z : Space) (n : z ∉ A) : F z = 0 := by
    simp [F,mt (@k z) n,mt (@j z) (mt (@k z) n),zero z n]
  obtain ⟨q,p⟩ := split_total i o ma j k off (x.1.congr u.symm)
    (y.1.congr v.symm) (r.1.congr w.symm)
  refine ⟨q,?_⟩
  rw [p,integral_congr_ae u,integral_congr_ae v,integral_congr_ae w]
  exact add_le_add (add_le_add x.2 y.2) r.2

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
