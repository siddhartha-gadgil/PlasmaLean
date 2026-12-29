/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicHazard

/-! # The physical six-slot ODE after auxiliary clipping is removed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


open Rel.Kernel.Local.Reaction (species_ae all_species_ae)

def incoming (b : Calibrated) (s : Sensors) (P : Parameters) :=
  combined P (s.theta b) (s.gain b P)

def flow (b : Calibrated) (s : Sensors) (P : Parameters) (V : ℝ → Cell) (t : ℝ) :=
  incoming b s P t (V t) - (P.loss+shift P) • (V t)

structure Track (b : Calibrated) (s : Sensors) (P : Parameters) (Q : ℝ)
    (u : Fin 6 → Space → ℝ) (V : ℝ → Cell) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (u i)
  invariant : ∀ i x y, ‖x‖ = ‖y‖ → u i x = u i y
  initial : ∀ i, ∀ᵐ x, V 0 (i,x) = u i x
  cont : Continuous V
  box : ∀ t ∈ Icc (0:ℝ) 10, Box s.v.M (V t)
  fuel : ∀ t ∈ Icc (0:ℝ) 10, Ceiling fuels P.A (V t)
  cap : ∀ t ∈ Icc (0:ℝ) 10, confined Q (V t)
  deriv : ∀ t ∈ Ioo (0:ℝ) 10, HasDerivAt V (flow b s P V t) t

variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : Fin 6 → Space → ℝ} {V : ℝ → Cell}

theorem track {e N : ℝ} (seed : Seed (charges e))
    (sm : ∀ i, ContDiff ℝ 1 (fun p => seed.val (i,p)))
    (inv : ∀ i x y, ‖x‖ = ‖y‖ → seed.val (i,x) = seed.val (i,y))
    (cap : ∀ y, y.2 ∉ closedBall (0:Space) Q → seed.val y = 0)
    (box : ∀ y, seed.val y ≤ P.A) (budget : P.A + 10*N ≤ s.v.M)
    (src : Mild.Source (charges e) 10 (P.loss + shift P) P.A N Q (incoming b s P)) :
    ∃ V, Track b s P Q (fun i p => seed.val (i,p)) V := by
  have j := seed.cont.integrable_of_hasCompactSupport (μ:=Species.μ) seed.compact
  let x : Cell := j.toL1 _
  have a : ⇑x =ᵐ[Species.μ] seed.val := Integrable.coeFn_toL1 _
  have z : Box P.A x := by
    filter_upwards [a] with y r
    rw [r]
    exact ⟨seed.nonneg _,box _⟩
  have d : confined Q x := by
    filter_upwards [a] with y r g
    rw [r,cap _ g]
  have p : (0:ℝ) ≤ 10 := by norm_num
  obtain ⟨V,h,j⟩ := orbit src p z d
  refine ⟨V,sm,inv,?_,h.cont,?_,fun t ht => (j t ht).2.1,fun t ht => (j t ht).2.2,
    fun t ht => derivative h (K := src.K) ⟨src.joint,fun t _ => src.lip t⟩ ht⟩
  · intro i
    rw [h.initial stays p]
    exact species_ae a i
  intro t ht
  exact (j t ht).1.mono ((add_le_add_right
    (mul_le_mul_of_nonneg_right ht.2 src.safe.growth) _).trans budget)

namespace Track

variable (r : Track b s P Q u V)
include r

theorem law (t : ℝ) (ht : t ∈ Icc 0 10) :
    ∀ᵐ y ∂Species.μ, flow b s P V t y =
      (s.theta b).value t (V t) * Rel.Kernel.Local.Reaction.physical P
        (fun p => V t (0,p)) (fun p => V t (1,p)) y +
        ((s.alphaRate b).val t (V t) * s.w.source b.ash 4 3 (V t) y +
          (s.coldRate b P).val t (V t) * s.v.source b.low 2 2 (V t) y +
          (s.hotRate b).val t (V t) * s.v.source b.high 2 2 (V t) y) := by
  have j : Box s.w.M (V t) := s.shared.symm ▸ r.box t ht
  filter_upwards [Lp.coeFn_sub (incoming b s P t (V t)) ((P.loss+shift P) • V t),
    Lp.coeFn_smul (P.loss+shift P) (V t),combined_eq P (s.theta b) (shift P) (r.fuel t ht)
      (s.gain b P) t,
    s.w.triple_ae s.v b (s.alphaRate b) (s.coldRate b P) (s.hotRate b) t j (r.box t ht)]
    with y l m h k
  change s.gain b P t (V t) y - shift P * V t y = _ at k
  rw [flow,l,Pi.sub_apply,m,Pi.smul_apply,smul_eq_mul,incoming,h,actual,k]

end Track

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
