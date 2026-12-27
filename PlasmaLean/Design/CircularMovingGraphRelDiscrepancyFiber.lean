/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTest

/-! # Reading a local absolute comparison on translated phase fibers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

abbrev Profile := Fin 6 → Point → ℝ

/-- A representative read a distance c from the origin. -/
def At (c : Space) (u : Total) (F : Profile) : Prop :=
  ∀ᵐ x : Space, ∀ i, ∀ᵐ p : Space, u (x+c,i,p) = F i (x,p)

def read (F : Fin 6 → Spacetime → Space → ℝ) (t : ℝ) : Profile :=
  fun i y => F i (WithLp.toLp 2 (t,y.1)) y.2

def instant (φ : Weight) (t : ℝ) : Profile := fun i x => φ i (t,x)

theorem read_rep {T : ℝ} {u : ℝ → Total} {F : Fin 6 → Spacetime → Space → ℝ}
    (a : Space) (j : ∀ i, Represents T i u (Function.uncurry (F i))) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), At a (u t) (read (fun i x => F i (move a x)) t) := by
  filter_upwards [ae_all_iff.mpr j] with t ht
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
    (ht i)] with x h
  filter_upwards [h] with p e
  have b : move a (WithLp.toLp 2 (t,x)) = WithLp.toLp 2 (t,x+a) := by
    rw [move,Pulse.offset,← WithLp.toLp_add]
    simp
  rw [read,b]
  exact e.symm

theorem shifted {P : Species.Phase → Prop} (c : Space) (h : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ x : Space, ∀ i : Fin 6, ∀ᵐ p : Space, P (x+c,i,p) :=
  ((measurePreserving_add_right volume c).quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod h)).mono fun _ e =>
      Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod e)

variable {c : Space} {u v : Total} {F H : Profile}

theorem At.diff (a : At c u F) (b : At c v H) : At c (u-v) (fun i x => F i x - H i x) := by
  filter_upwards [a,b,shifted c (Lp.coeFn_sub u v)] with x h k l
  intro i
  filter_upwards [h i,k i,l i] with p e f g
  rw [g,Pi.sub_apply,e,f]

theorem At.modulus (a : At c u F) : At c (absolute u) (fun i x => |F i x|) := by
  filter_upwards [a,shifted c (absolute_ae u)] with x h k
  intro i
  filter_upwards [h i,k i] with p e f
  rw [f,e]

theorem at_density {χ : Weight} (a : Test (offsetTest c χ)) (t : ℝ) :
    At c (a.density t) (instant χ t) := by
  filter_upwards [shifted c (a.density_ae t)] with x h
  intro i
  filter_upwards [h i] with p e
  rw [e]
  simp only [eval,offsetTest,instant,add_sub_cancel_right]

def total (F : Profile) := ∫ x : Space, ∑ i, ∫ p : Space, F i (x,p)

theorem total_eq {f : Species.Phase → ℝ} (m : Integrable f ν)
    (a : Space) (h : ∀ᵐ x : Space, ∀ i, ∀ᵐ p : Space, f (x+a,i,p) = F i (x,p)) :
    (∫ z, f z ∂ν) = total F := by
  unfold total
  rw [integral_prod _ m,← integral_add_right_eq_self (fun x => ∫ y, f (x,y) ∂Species.μ) a]
  apply integral_congr_ae
  filter_upwards [h,(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
    m.prod_right_ae] with x e i
  rw [integral_prod _ i,integral_count]
  exact Finset.sum_congr rfl fun j _ => integral_congr_ae (e j)

theorem At.moment_eq {φ : Weight} (a : At c u F) (t : ℝ) (w : Test φ) :
    moment (offsetTest c φ) t u = total (fun i x => F i x * φ i (t,x)) := by
  apply total_eq ((offset_test c w).weighted t u) c
  filter_upwards [a] with x h
  intro i
  filter_upwards [h i] with p e
  simp only [e,eval,offsetTest,add_sub_cancel_right]

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
