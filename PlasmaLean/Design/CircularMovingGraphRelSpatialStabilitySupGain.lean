/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupOutlet

/-! # A calculus of pointwise Lipschitz bounds for kinetic source terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local
variable {P : Parameters} {u v : Cell} {δ L C : ℝ}


variable {F G : ℝ → Cell → Cell} {M : ℝ}

theorem Close.add {u' v' : Cell} {ε : ℝ} (h : Close u v δ) (j : Close u' v' ε) :
    Close (u+u') (v+v') (δ+ε) := by
  filter_upwards [h,j,Lp.coeFn_add u u',Lp.coeFn_add v v'] with y a b c d
  rw [c,d,Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add a b)

theorem Close.zero (b : Box M u) : Close u 0 M := by
  filter_upwards [b,Lp.coeFn_zero ℝ 1 Species.μ] with y h e
  rw [e,Pi.zero_apply,sub_zero,abs_of_nonneg h.1]
  exact h.2

theorem Close.smul {a : ℝ} (h : Close u v δ) : Close (a • u) (a • v) (|a| * δ) := by
  filter_upwards [h,Lp.coeFn_smul a u,Lp.coeFn_smul a v] with y k i j
  rw [i,j,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left k (abs_nonneg a)

/-- Local Lipschitz continuity in the essential supremum with
uniform constants on every prescribed phase and support box. -/
def Stable (F : ℝ → Cell → Cell) :=
  ∀ (M L : ℝ), 0 ≤ M → ∃ K : ℝ, 0 ≤ K ∧ ∀ {u v : Cell} {δ : ℝ} (t : ℝ),
    Box M u → Box M v → confined L u → confined L v →
    0 ≤ δ → Close u v δ → Close (F t u) (F t v) (K*δ)

theorem Stable.add (a : Stable F) (b : Stable G) :
    Stable (fun t u => F t u+G t u) := by
  intro M L m
  obtain ⟨A,p,w⟩ := a M L m
  obtain ⟨B,q,h⟩ := b M L m
  refine ⟨A+B,add_nonneg p q,?_⟩
  intro u v δ t j k l d i g
  rw [add_mul]
  exact (w t j k l d i g).add (h t j k l d i g)

theorem scalar (a : ℝ) : Stable (fun _ u => a • u) :=
  fun _ _ _ => ⟨|a|,abs_nonneg _,fun _ _ _ _ _ _ j => j.smul⟩

theorem Stable.activate (h : Stable F) (z : ∀ t, F t 0 = 0)
    {r : ℝ → Cell → ℝ} {D K : ℝ≥0} (m : ∀ t u, r t u ∈ Icc (0:ℝ) D)
    (k : ∀ t, LipschitzWith K (r t)) :
    Stable (fun t u => r t u • F t u) := by
  intro M L p
  obtain ⟨A,a,b⟩ := h M L p
  let V := Species.μ.real (allSlots L)
  have g : 0 ≤ V := measureReal_nonneg
  refine ⟨D*A + K*V*(A*M),by positivity,?_⟩
  intro u v δ t bu bv l n d j
  have i : |r t u-r t v| ≤ K*V*δ := by
    rw [← Real.norm_eq_abs,mul_assoc]
    exact ((k t).norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left
      (j.one l n) (NNReal.coe_nonneg _))
  have w : Close (F t v) 0 (A*M) := by
    rw [← z t]
    exact b t bv ((Lp.coeFn_zero ℝ 1 Species.μ).mono fun _ x => x.symm ▸ left_mem_Icc.mpr p)
      n ((Lp.coeFn_zero ℝ 1 Species.μ).mono fun _ x _ => x) p (Close.zero bv)
  filter_upwards [b t bu bv l n d j,w,Lp.coeFn_smul (r t u) (F t u),
    Lp.coeFn_smul (r t v) (F t v),Lp.coeFn_zero ℝ 1 Species.μ] with y h f q s e
  rw [e,Pi.zero_apply,sub_zero] at f
  rw [q,s,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    show r t u*F t u y-r t v*F t v y =
      r t u*(F t u y-F t v y)+(r t u-r t v)*F t v y by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (m t u).1]
  linarith only [mul_le_mul (m t u).2 h (abs_nonneg _) D.coe_nonneg,
    mul_le_mul i f (abs_nonneg _) (by positivity)]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
