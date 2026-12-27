/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitStrong

/-! # Singular angular generator on moving kinetic patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup RelJump
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open scoped NNReal ENNReal ContDiff

variable {L : ℝ} {P : Parameters} {s : Sensors} {v : ℕ → Cell} {u : Cell}

variable {φ : Weight} {r : Fin 6 → ℝ → ℝ} {δ : ℕ → ℝ} {S : ℝ}


theorem phase_eval (w : Total) (c : Space) (G : Phase → ℝ)
    (j : Integrable (fun z => w z * G z) Species.ν) :
    (∫ z, w z * G z ∂Species.ν) =
      ∫ x, ∫ y, atPoint w (x+c) y * G (x+c,y) ∂Species.μ := by
  rw [integral_prod _ j,← integral_add_right_eq_self
    (fun x => ∫ y, w (x,y) * G (x,y) ∂Species.μ) c]
  apply integral_congr_ae
  have l : ∀ᵐ x : Space, ∀ᵐ y ∂Species.μ, atPoint w x y = w (x,y) :=
    RelFiber.curry_ae ENNReal.one_ne_top w
  filter_upwards [(measurePreserving_add_right volume c).quasiMeasurePreserving.ae l] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  exact congrArg (· * G (x+c,y)) hy.symm

theorem phase_integral (a : Test φ) (h : ∀ i, Measurable (r i)) (d : ℝ)
    (c : Space) (t : ℝ) (w : Total) :
    let X := fun x : Space => WithLp.toLp 2 (t,x-c)
    let G := fun z : Phase => rotTest φ r d (X z.1) z.2
    (∫ z, w z * G z ∂Species.ν) =
      ∫ x, cellJump φ r d (WithLp.toLp 2 (t,x)) (atPoint w (x+c)) := by
  intro X G
  have mx : Continuous X := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous.comp
    (continuous_const.prodMk (continuous_id.sub continuous_const))
  have mx' : Measurable (fun z : Phase => (X z.1,z.2)) :=
    (mx.measurable.comp measurable_fst).prodMk measurable_snd
  have m : Measurable G := by
    change Measurable (Function.uncurry (rotTest φ r d) ∘ (fun z : Phase => (X z.1,z.2)))
    exact (rot_meas a h d).comp mx'
  obtain ⟨B,_,bd⟩ := rot_bound a r d
  have j : Integrable (fun z => w z * G z) Species.ν :=
    (L1.integrable_coeFn w).mul_bdd m.aestronglyMeasurable (ae_of_all _ fun z => bd (X z.1) z.2)
  rw [phase_eval w c G j]
  simp only [G,X,add_sub_cancel_right,cellJump,integralTest]

theorem jump_moment (a : Test φ) (h : ∀ i, Measurable (r i)) (d : ℝ)
    (c : Space) (t : ℝ) (w : Total) :
    moment (offsetTest c φ) t ((multi h d).generator 1 d w) =
      ∫ x, cellJump φ r d (WithLp.toLp 2 (t,x)) (atPoint w (x+c)) := by
  let X := fun x : Space => WithLp.toLp 2 (t,x-c)
  let G := fun z : Phase => rotTest φ r d (X z.1) z.2
  have eq : moment (offsetTest c φ) t ((multi h d).generator 1 d w) =
      (∫ z, w z * G z ∂Species.ν) := by
    have k := offset_test c a
    obtain ⟨C,b⟩ := k.bound
    have q (z : Phase) : ‖eval (offsetTest c φ) t z‖ ≤ C := by
      simpa only [Complex.norm_real] using b t z
    rw [moment,adjoint _ (multi_paired h d) d (k.eval_cont t) q w]
    apply integral_congr_ae
    filter_upwards with z
    unfold G rotTest AngleTest.operator
    simp only [eval,offsetTest,RelJump.Law.phase,multi,radialTurn,RelJump.angle,cellTest,X]
    rfl
  rw [eq]
  exact phase_integral a h d c t w

theorem jump_cut (a : Test φ) (h : ∀ i, Measurable (r i)) (d : ℝ)
    (c : Space) {A : ℝ} (p : 0 ≤ A) (ps : 0 ≤ S) (w : ℝ → Total) :
    (∫ t in (0:ℝ)..A, ∫ x, Rel.Kernel.Local.Reaction.patch (region S φ)
      (fun v y => cellJump φ r d (WithLp.toLp 2 (v,y)) (atPoint (w v) (y+c))) t x) =
      ∫ t in (0:ℝ)..min A S, moment (offsetTest c φ) t ((multi h d).generator 1 d (w t)) := by
  apply interval_cut p ps
  · intro t ht
    rw [jump_moment a h]
    apply integral_congr_ae
    filter_upwards with x
    unfold Rel.Kernel.Local.Reaction.patch
    by_cases i : WithLp.toLp 2 (t,x) ∈ region S φ
    · rw [indicator_of_mem i]
    rw [indicator_of_notMem i]
    simp [cellJump,integralTest,rotTest,AngleTest.operator,region_off ht i]
  intro t b
  apply integral_eq_zero_of_ae
  filter_upwards with x
  exact indicator_of_notMem (show WithLp.toLp 2 (t,x) ∉ region S φ from
    fun l => (not_lt.mpr b) l.1.2) _

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
