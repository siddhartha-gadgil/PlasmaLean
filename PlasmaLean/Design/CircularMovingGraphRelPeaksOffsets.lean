/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksClosed

/-! # Kinetic current on a short interval of physical offsets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

variable {K A : ℝ}

variable {δ ρ B η : ℝ} {κ : ℝ≥0}


theorem nearby_offsets (he : 0 < ε) (pl : 0 < Λ) (ht : t ∈ Icc (0:ℝ) 10)
    (bound : ∀ b ∈ Ioc 0 δ, ∀ z : ℝ, |z| ≤ 1 → slabRate r z b t ≤ K)
    {x y : ℝ} (hx : -SI.light < x) (hy : y < SI.light) (l : x < y)
    (short : y-x ≤ 2 * SI.light * δ) :
    (∫ s in Ioc x y, ‖amperes r t s‖) ≤ (SI.light^2*K) * (y-x) := by
  have c := light_pos
  let z := (x+y)/(2*SI.light)
  let b := (y-x)/(2*SI.light)
  have p : 0 < 2*SI.light := by positivity
  have bz : |z| ≤ 1 := by
    rw [abs_le]
    unfold z
    rw [le_div_iff₀ p,div_le_iff₀ p]
    constructor <;> linarith
  have bb : b ∈ Ioc (0:ℝ) δ :=
    ⟨div_pos (sub_pos.mpr l) p,(div_le_iff₀ p).mpr (short.trans_eq (mul_comm _ _))⟩
  have e : aperture z b = Ioo x y := by
    have a : SI.light*z-SI.light*b = x := by unfold z b; field_simp; ring
    have d : SI.light*z+SI.light*b = y := by unfold z b; field_simp; ring
    rw [aperture,a,d]
  have g := slab_si (r:=r) he pl ht z b
  rw [e,setIntegral_congr_set Ioo_ae_eq_Ioc] at g
  have a := bound b bb z bz
  rw [slabRate,inv_mul_le_iff₀ (mul_pos (by norm_num) bb.1)] at a
  refine g.trans ((mul_le_mul_of_nonneg_left a (pow_pos c 3).le).trans_eq ?_)
  unfold b
  field_simp

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
