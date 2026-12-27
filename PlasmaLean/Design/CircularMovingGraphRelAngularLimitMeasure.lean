/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitUniform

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

def rotTest (φ : Weight) (r : Fin 6 → ℝ → ℝ) (d : ℝ) (x : Spacetime)
    (y : Species.Momentum) :=
  AngleTest.operator (fun v => cellTest φ x (y.1,v)) y.2 (r y.1 ‖y.2‖) d

def cellJump (φ : Weight) (r : Fin 6 → ℝ → ℝ) (d : ℝ) (x : Spacetime) :=
  integralTest (rotTest φ r d x)

def cellLap (φ : Weight) (r : Fin 6 → ℝ → ℝ) (x : Spacetime) (u : Cell) :=
  ∑ i, ∫ v, u (i,v) * (r i ‖v‖ * AngleTest.lap (fun p => cellTest φ x (i,p)) v)

theorem rot_meas (a : Test φ) (h : ∀ i, Measurable (r i)) (d : ℝ) :
    Measurable (Function.uncurry (rotTest φ r d)) := by
  have m := (laboratory a volume).joint
  have g (j) := m.comp (measurable_fst.prodMk (((multi h d).preserves j).measurable.comp measurable_snd))
  exact (((Finset.measurable_fun_sum Finset.univ (fun j _ => g j)).div_const 6).sub m).div_const d

theorem rot_bound (a : Test φ) (r : Fin 6 → ℝ → ℝ) (d : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖rotTest φ r d x y‖ ≤ B := by
  obtain ⟨C,b⟩ := a.bound
  have k (x : Spacetime) (y : Species.Momentum) : ‖cellTest φ x y‖ ≤ |C| := by
    simpa only [Complex.norm_real,cellTest,eval] using (b x.fst (x.snd,y)).trans (le_abs_self _)
  refine ⟨((∑ _j : Turn, |C|)/‖(6:ℝ)‖+|C|)/‖d‖,by positivity,?_⟩
  intro x y
  unfold rotTest AngleTest.operator
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ?_ (k x y))
  rw [norm_div]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ => k x _)) (norm_nonneg _)

theorem jump_meas (a : Test φ) (h : ∀ i, Measurable (r i)) (d : ℝ)
    {σ : Measure Spacetime} {U : Spacetime → Cell} (j : AEStronglyMeasurable U σ) :
    AEStronglyMeasurable (fun x => cellJump φ r d x (U x)) σ := by
  let A : Cell → Spacetime → ℝ := fun v x => cellJump φ r d x v
  have m (v : Cell) : Measurable (A v) := by
    have g : StronglyMeasurable (Function.uncurry
        (fun x y => v y * rotTest φ r d x y)) :=
      (((Lp.stronglyMeasurable v).measurable.comp measurable_snd).mul
        (rot_meas a h d)).stronglyMeasurable
    exact (g.integral_prod_right (ν := Species.μ)).measurable
  obtain ⟨C,p,b⟩ := rot_bound a r d
  have k := j.stronglyMeasurable_mk
  have b' : Measurable (fun x => A (j.mk U x) x) := by
    refine measurable_of_tendsto_metrizable
      (fun n => (k.approx n).measurable_bind A m) (tendsto_pi_nhds.mpr fun x => ?_)
    exact ((integralTest_lip ((rot_meas a h d).of_uncurry_left (x:=x)) p (b x)).continuous.tendsto _).comp
      (k.tendsto_approx x)
  exact b'.aestronglyMeasurable.congr (j.ae_eq_mk.symm.mono fun x e =>
    congrArg (fun v => A v x) e)

theorem jump_split (a : Test φ) (h : ∀ i, Measurable (r i)) (d : ℝ) (x : Spacetime)
    (u : Cell) :
    cellJump φ r d x u = ∑ i, ∫ v, u (i,v) * rotTest φ r d x (i,v) := by
  obtain ⟨_,_,b⟩ := rot_bound a r d
  have k := (L1.integrable_coeFn u).mul_bdd
    ((rot_meas a h d).of_uncurry_left (x:=x)).aestronglyMeasurable (ae_of_all _ (b x))
  rw [cellJump,integralTest,integral_prod _ k,integral_count]

theorem slice_smooth (c : ∀ i, ContDiff ℝ 2 (φ i)) (i : Fin 6) :
    ContDiff ℝ 2 (Function.uncurry (fun (x : Spacetime) (v : Space) => cellTest φ x (i,v))) :=
  (c i).comp (show ContDiff ℝ 2 (fun z : Spacetime × Space =>
    (z.1.fst,z.1.snd,z.2)) by
      have k := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).contDiff (n:=2) |>.comp
        (contDiff_fst (E:=Spacetime) (F:=Space))
      exact k.fst.prodMk (k.snd.prodMk contDiff_snd))

def Singular (L : ℝ) (r : Fin 6 → ℝ → ℝ) : Prop :=
  ∀ i, ∃ M, AngleTest.Rate (L+1) M (fun v => r i ‖v‖)

theorem jump_converges (a : Test φ) (c : ∀ i, ContDiff ℝ 2 (φ i))
    (h : ∀ i, Measurable (r i)) (b : Singular L r) (d : Tendsto δ atTop (𝓝[>] 0))
    (x : Spacetime) (e : CellLimit P s L v u) :
    Tendsto (fun n => cellJump φ r (δ n) x (v n)) atTop (𝓝 (cellLap φ r x u)) := by
  simp_rw [jump_split a h]
  exact tendsto_finsetSum _ fun i _ => slot_angle e i (cslot (slice_smooth c i) x) (b i).choose_spec d

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Sample
