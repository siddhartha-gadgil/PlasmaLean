/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySmoothStep

/-! # Strong cell-space expansion from the calibrated radial laws -/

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

namespace Invariance


private theorem first {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℝ → X} (cf : Continuous f) (cg : Continuous g) {h ε : ℝ}
    (a : ∀ t ∈ Ioo (0:ℝ) 10, ‖f (t+h)-(f t + h • g t)‖ ≤ ε) :
    ‖f (0+h)-(f 0 + h • g 0)‖ ≤ ε := by
  have e : Continuous (fun t => ‖f (t+h)-(f t + h • g t)‖) := by fun_prop
  exact le_of_tendsto (e.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0))
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 10))).mono a)

variable {a : Rel.Kernel.Preparation} {c ρ : ℝ} {z : Rel.Kernel.Zone a c ρ}
    (i : Inventory z)

/-- The cell-space first-order estimate is uniform in time for
each auxiliary trajectory. No modulus uniform in density is needed. -/
theorem radial_expansion {F : ℝ → Cell → Cell}
    (cont : Continuous (fun t => F t (i.cell t)))
    (slope : ∀ t ∈ Ioo (0:ℝ) 10, ∀ᵐ y ∂Species.μ, dt i.profile t y = F t (i.cell t) y) :
    Expansion i.cell F := by
  intro ε p
  obtain ⟨S,k,off⟩ := i.bounded_support
  let M := Species.μ.real S
  have m : 0 ≤ M := measureReal_nonneg
  let η := ε/(M+1)
  have b : 0 < η := by unfold η; positivity
  obtain ⟨δ,d,r⟩ := local_step i.smooth k b
  have a (t) (ht : t ∈ Ioo (0:ℝ) 10) (h) (hh : h ∈ Ioc (0:ℝ) δ) :
      ‖i.cell (t+h) - (i.cell t + h • F t (i.cell t))‖ ≤ ε*h := by
    let G := i.cell (t+h) - (i.cell t + h • F t (i.cell t))
    have u : Integrable (S.indicator (fun _ => η*h)) Species.μ :=
      (integrableOn_const k.measure_lt_top.ne).integrable_indicator k.measurableSet
    rw [L1.norm_eq_integral_norm]
    refine (integral_mono_ae (L1.integrable_coeFn G).norm u ?_).trans ?_
    · filter_upwards [Lp.coeFn_sub (i.cell (t+h)) (i.cell t + h • F t (i.cell t)),
        Lp.coeFn_add (i.cell t) (h • F t (i.cell t)),Lp.coeFn_smul h (F t (i.cell t)),
        i.cell_ae (t+h),i.cell_ae t,slope t ht] with y q w j a l e
      unfold G
      rw [q,Pi.sub_apply,w,Pi.add_apply,j,Pi.smul_apply,smul_eq_mul,a,l,← e]
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        exact r t (Ioo_subset_Icc_self ht) h hh y hy
      have zero : dt i.profile t y = 0 := by
        have der : HasDerivAt (fun s => value i.profile s y) (dt i.profile t y) t := by
          rcases y with ⟨f,x⟩
          rw [i.dt_eq]
          exact ((i f).partialTime_spec x t).const_mul ρ
        rw [show (fun s => value i.profile s y) = fun _ => (0:ℝ) from funext
          (fun s => off s y hy)] at der
        exact der.unique (hasDerivAt_const _ _)
      simp [hy,off _ y hy,zero]
    rw [integral_indicator k.measurableSet,setIntegral_const,smul_eq_mul]
    have q : η * (M+1) = ε := div_mul_cancel₀ _ (by positivity)
    change M * (η*h) ≤ _
    linarith only [congrArg (· * h) q, mul_pos b hh.1]
  refine ⟨δ,d,?_⟩
  intro t ht h hh
  rcases ht.1.eq_or_lt with l|l
  · subst t
    exact first i.continuous cont (fun t ht => a t ht h hh)
  exact a t ⟨l,ht.2⟩ h hh

end Invariance

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
