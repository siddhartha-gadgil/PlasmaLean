/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFieldMix

/-! # Summing the first and second field moments without assuming pointwise bounds in the layer -/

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


namespace FieldCost
open Stability (pack packing packing_nonneg)

def densityCost (B : ℝ) := B/volume.real (ball (0:Space) (1/4))
theorem density_nonneg (b : 0 ≤ B) : 0 ≤ densityCost B :=
  div_nonneg b measureReal_nonneg

theorem pack_subset {E D : Set Space} {f : Space → ℝ} {A : ℝ}
    (fD : volume D ≠ ⊤) (m : MeasurableSet E)
    (n : ∀ x, 0 ≤ f x) (a : 0 ≤ A)
    (room : ∀ x ∈ E, ball x 1 ⊆ D)
    (loc : ∀ x ∈ E, IntegrableOn f (ball x 1) ∧ ∫ z in ball x 1, f z ≤ A) :
    (∫ z in E, f z) ≤ packing D * A := by
  have s : E ⊆ D := fun x hx => room x hx (mem_ball_self zero_lt_one)
  have u := sdiff_sdiff_cancel_left s
  obtain ⟨F,j⟩ := pack (D:=D) (E:=D \ E) fD (by rw [u]; exact room)
  exact j.integral m u.ge n a (fun x i => loc x (u.le (j.inside i)))

theorem band_room (v : Device τ β) (w Λ : ℝ) :
    ∀ x ∈ transitionZone v w Λ, ball x 1 ⊆ transitionZone v (w+1) Λ := by
  intro x hx y hy
  obtain ⟨z,h,k⟩ := mem_thickening_iff.mp hx
  exact mem_thickening_iff.mpr ⟨z,h,(dist_triangle y x z).trans_lt
    ((add_lt_add (mem_ball.mp hy) k).trans_eq (by ring))⟩

theorem packed {G : ℝ} (p : 1 ≤ Λ) (pw : 0 < w) (pr : 0 ≤ R)
    (a : 0 ≤ A) (g : 0 ≤ G) (f : Space → ℝ) (n : ∀ x, 0 ≤ f x)
    (d : volume.real (transitionZone v (w+1) Λ) ≤ B*(w+14)*Λ^2)
    (i : IntegrableOn f (closedBall 0 (Λ*R)))
    (off : ∀ᵐ z, z ∉ closedBall 0 (Λ*R) → f z = 0)
    (u : ∀ b, Clear v w Λ 13 b → IntegrableOn f (ball b 1) ∧
      (∫ x in ball b 1, f x) ≤ A * (w/Λ))
    (cap : ∀ b, IntegrableOn f (ball b 1) ∧ (∫ x in ball b 1, f x) ≤ G) :
    (∫ x, f x) ≤ fullCost A (densityCost B) R G * (w+14) * Λ^2 := by
  let E := transitionZone v w Λ
  let O := closedBall (0:Space) (Λ * R)
  have o : MeasurableSet O := measurableSet_closedBall
  have me : MeasurableSet E := isOpen_thickening.measurableSet
  have pl := zero_lt_one.trans_le p
  have e : (∫ x, f x) = (∫ x in O \ E, f x) + ∫ x in O ∩ E, f x := by
    have j : Disjoint (O \ E) (O ∩ E) := disjoint_left.mpr fun _ hx hy => hx.2 hy.2
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero off,← setIntegral_union j (o.inter me)
      (i.mono_set sdiff_subset) (i.mono_set inter_subset_left),sdiff_union_inter]

  have h := pack_subset (D:=closedBall (0:Space) (Λ*(R+1))) measure_closedBall_lt_top.ne
    (o.diff me) n (mul_nonneg a (div_pos pw pl).le) (by
      intro x hx y hy
      rw [mem_closedBall]
      exact (dist_triangle y x _).trans (by
        linarith only [mem_closedBall.mp hx.1,p,mem_ball.mp hy]))
    (fun x hx => u _ hx.2)
  have j := (expand_bounded pl (LaunchStress.faces_compact v).isBounded).thickening
    (δ:=w+1+13)
  have k := pack_subset (D:=transitionZone v (w+1) Λ) j.measure_lt_top.ne (o.inter me)
    n g (fun x hx => band_room v w Λ x hx.2) (fun x _ => cap x)
  have l : packing (transitionZone v (w+1) Λ) ≤ densityCost B * (w+14) * Λ^2 := by
    refine (div_le_div_of_nonneg_right d measureReal_nonneg).trans_eq ?_
    unfold densityCost
    ring
  rw [e]
  refine (add_le_add h (k.trans (mul_le_mul_of_nonneg_right l g))).trans ?_
  unfold fullCost
  rw [pack_volume pl (by positivity)]
  have k : packing (closedBall (0:Space) (R+1)) * Λ^3 * (A * (w/Λ)) =
      packing (closedBall (0:Space) (R+1)) * A * w * Λ^2 := by field_simp
  rw [k]
  linarith only [mul_nonneg (mul_nonneg (packing_nonneg (closedBall (0:Space) (R+1))) a)
    (sq_nonneg Λ)]

end FieldCost

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
