/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEveryEnvelope

/-! # Returning phase representatives to measured kinetic cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

namespace Every

variable {b : Calibrated} {P : Parameters} {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S L R M : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}

def cellRep (P : Parameters) (M R L : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Space)
    (y : Species.Momentum) := max 0 (min (envelope P M R L (x,y)) (f t (x,y)))

variable {f : ℝ → Phase → ℝ}

theorem rep_meas (P : Parameters) (M R L : ℝ) (mf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (Function.uncurry (cellRep P M R L f))) :=
  measurable_const.max
    (((env_meas ..).comp (measurable_fst.snd.prodMk measurable_snd)).min
      (mf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))))

theorem rep_mem (pm : 0 ≤ M) (t : ℝ) (x : Space) (y : Species.Momentum) :
    cellRep P M R L f t x y ∈ Icc 0 (envelope P M R L (x,y)) :=
  ⟨le_max_left ..,max_le (env_zero P pm _) (min_le_left ..)⟩

theorem rep_int (P : Parameters) (pm : 0 ≤ M) (mf : Measurable (Function.uncurry f))
    (t : ℝ) (x : Space) : Integrable (cellRep P M R L f t x) Species.μ :=
  by
  have j : Measurable (cellRep P M R L f t x) := by
    have w : Measurable (fun y : Species.Momentum => (x,y)) := measurable_const.prodMk measurable_id
    exact measurable_const.max (((env_meas P M R L).comp w).min
      ((show Measurable (f t) from mf.of_uncurry_left).comp w))
  refine (env_cell P pm x (L:=L) (R:=R)).mono' j.aestronglyMeasurable ?_
  filter_upwards with y
  have h := rep_mem (f:=f) (P:=P) (R:=R) (L:=L) pm t x y
  exact (Real.norm_of_nonneg h.1).trans_le h.2

def cells (P : Parameters) (pm : 0 ≤ M) (R L : ℝ) (mf : Measurable (Function.uncurry f))
    (t : ℝ) (x : Space) : Cell := (rep_int P pm mf t x (R:=R) (L:=L)).toL1 _

theorem cells_meas (P : Parameters) (pm : 0 ≤ M) (R L : ℝ) (mf : Measurable (Function.uncurry f)) :
    StronglyMeasurable (Function.uncurry (cells P pm R L mf)) := by
  apply RegionalLimit.dist_meas
  intro v
  have k : StronglyMeasurable (Function.uncurry (fun (x : ℝ × Space) y =>
      ‖cellRep P M R L f x.1 x.2 y - v y‖)) :=
    ((rep_meas P M R L mf).sub ((Lp.stronglyMeasurable v).measurable.comp
      measurable_snd)).norm.stronglyMeasurable
  have j := k.integral_prod_right (ν:=Species.μ)
  refine Eq.mp (congrArg Measurable (funext ?_)) j.measurable
  intro t
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (cells P pm R L mf t.1 t.2) v,
    (rep_int P pm mf t.1 t.2 (R:=R) (L:=L)).coeFn_toL1] with y h e
  exact congrArg (fun r => ‖r‖) ((congrArg (· - v y) e.symm).trans h.symm)

theorem cells_bound (P : Parameters) (pm : 0 ≤ M) (R L : ℝ) (mf : Measurable (Function.uncurry f))
    (t : ℝ) (x : Space) :
    let u := cells P pm R L mf t x
    Box M u ∧ Ceiling fuels P.A u ∧
      (∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) L → u y = 0) ∧
      (x ∉ closedBall (0:Space) R → u = 0) := by
  let u := cells P pm R L mf t x
  have h : ∀ᵐ y ∂Species.μ, u y ∈ Icc 0 (envelope P M R L (x,y)) := by
    filter_upwards [(rep_int P pm mf t x (R:=R) (L:=L)).coeFn_toL1] with y e
    exact (e.symm ▸ rep_mem (P:=P) (f:=f) (R:=R) (L:=L) pm t x y)
  have k := h.mono fun y d => (env_iff P pm (x,y) _).mp d
  refine ⟨k.mono fun _ j => j.1,k.mono fun _ j => j.2.1,
    k.mono fun _ j => j.2.2.1,fun d => Lp.ext ?_⟩
  filter_upwards [k,Lp.coeFn_zero ℝ 1 Species.μ] with y a e
  exact (a.2.2.2 d).trans e.symm

theorem cells_eq (P : Parameters) (pm : 0 ≤ M) (R L : ℝ) (mf : Measurable (Function.uncurry f))
    {t : ℝ} {v : Phase → ℝ} (h : f t =ᵐ[ν] v)
    (b : ∀ᵐ z ∂ν, v z ∈ Icc 0 (envelope P M R L z)) :
    ∀ᵐ x, ⇑(cells P pm R L mf t x) =ᵐ[Species.μ] fun y => v (x,y) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (h.and b)] with x e
  filter_upwards [e,(rep_int P pm mf t x (R:=R) (L:=L)).coeFn_toL1] with y d j
  refine j.trans ?_
  rw [cellRep,d.1,min_eq_right d.2.2,max_eq_right d.2.1]

open Sample

theorem pairing {t : ℝ} {v : Phase → ℝ} (hv : Integrable v ν) (u : Space → Cell)
    (a : ∀ᵐ x, ⇑(u x) =ᵐ[Species.μ] fun y => v (x,y)) {φ : Weight} (test : Test φ) :
    (∫ x, integralTest (cellTest φ (WithLp.toLp 2 (t,x))) (u x)) = ∫ y, v y * eval φ t y ∂ν := by
  have n : Integrable (fun z => v z * eval φ t z) ν := by
    obtain ⟨C,b⟩ := test.bound
    exact hv.mul_bdd (test.eval_cont t).measurable.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Complex.norm_real] using b t z)
  rw [integral_prod _ n]
  apply integral_congr_ae
  filter_upwards [a] with x q
  apply integral_congr_ae
  filter_upwards [q] with y j
  exact congrArg (· * eval φ t (x,y)) j

end Every

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
