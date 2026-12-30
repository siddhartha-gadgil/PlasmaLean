/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureRate

/-! # Uniform comparison away from the smoothed interfaces up to first stop -/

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
  {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}



variable (g : Benchmark v s P T L e Y V) (a : Profile J x e w Λ Rₘ C K D S)

/-- The joint error estimate holds on each time slice up to the stop.
The first term tends to zero at fixed device size under removal of
regularization. The second term tracks any prescribed initial error. -/
theorem Benchmark.control_run (m : Run v pw pl e T p P P₀ R N Q L s a.data.total k h δ)
    (ap : 0 ≤ A) (atime : A ≤ m.time) (pr : 0 ≤ r) (size : r+A+ε ≤ J₀)
    (unit : k.UnitAt ε) (pos : 0 < ε) (small : 0 < δ)
    (off : Clear v w Λ (J₀+ε) (b+z))
    {U : ℝ} (initial : phaseDistance b z J₀ a.data.total Y 0 ≤ U) :
    Near b z r A ap Y k (field v pw pl) (prefixHistory (atime.trans m.le) m.u)
      m.f (g.rimCost N A J₀ ε + g.factor * U) := by
  have le := atime.trans m.le
  have cap (t : ℝ) (ht : t ∈ Icc 0 A) : ∀ᵐ z ∂ν, L < ‖z.2.2‖ → m.f t z = 0 :=
    (m.support t (Icc_subset_Icc_right atime ht)).mono fun _ o y =>
      o (fun w => y.not_ge (mem_closedBall_zero_iff.mp w))
  have budget (t : ℝ) (ht : t ∈ Icc 0 A) : P.A+t*N ≤ P.A+A*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right ht.2 m.source.safe.growth) _
  have near := Departure.near (m.full.prefix ap le) small
    g.ref.smooth g.ref.compact g.ref.radial g.control g.pm g.pc
    (fun t ht => g.ref.agrees t (Icc_subset_Icc_right le ht))
    (fun t ht => g.ref.ode t (Ioo_subset_Ioo_right le ht))
    cap (fun t ht => g.ref.mem t (Icc_subset_Icc_right le ht))
    (fun t ht => g.ref.cap t (Icc_subset_Icc_right le ht))
    (field_ae v pw pl) b z (off.departure pw pl (by linarith) u)
    unit pos.le le_rfl (by linarith) budget pos (show r ≤ J₀-ε-A by linarith)
  rw [m.full.initial] at near
  have n : 0 ≤ phaseDistance b z J₀ a.data.total Y 0 := integral_nonneg fun _ => sq_nonneg _
  have c := (fixed_amplification (charges e) A (P.A+A*N) g.c J₀ g.m L ε n initial).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (amplification_mono _ ap le g.pc g.pm L) (n.trans initial)) _)
  intro t ht
  obtain ⟨i,j,k⟩ := near t ht
  exact ⟨i.trans c,j.trans c,k.trans c⟩

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
