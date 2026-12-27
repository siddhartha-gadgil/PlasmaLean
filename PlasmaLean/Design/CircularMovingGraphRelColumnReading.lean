/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRegion

/-! # Joint spacetime measurability for a transported test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction
open Mild.Pulse (Sample Weight Test)
open Pulse.Transport
open Average (Spacetime)

variable {S C L A b : ℝ} {τ : ℕ → ℝ} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters}
    {D H : ℕ → Field} {X Y : ℝ × Space → Space} {ι : ℕ → ℕ}
    {m q : Fin 6 → ℝ} {φ : Weight}

open Average (V V_smooth)

def streamAt (m q : Fin 6 → ℝ) (φ : Weight) (X Y : ℝ × Space → Space)
    (x : ℝ × Space) := streaming m q φ x.1 x.2 (values (X x) (Y x))

theorem streamAt_cont (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (D H : Field) :
    Continuous (Function.uncurry (streamAt m q φ
      (Function.uncurry D.val) (Function.uncurry H.val))) := by
  have c : Continuous (fun y : Species.Momentum => V (m y.1) y.2) :=
    continuous_prod_of_discrete_left.mpr fun i => (V_smooth (pm i)).continuous
  have k : Continuous (fun y : Species.Momentum => Pulse.Transport.kick (m y.1) (q y.1) y.2) :=
    continuous_prod_of_discrete_left.mpr fun i => kick_cont (pm i) (q i)
  have l : Continuous (fun y : Fin 6 × ℝ × Point => fderiv ℝ (φ y.1) y.2) :=
    continuous_prod_of_discrete_left.mpr fun i => (d i).continuous_fderiv one_ne_zero
  have a := l.comp (show Continuous (fun z : (ℝ × Space) × Species.Momentum =>
    (z.2.1,z.1.1,z.1.2,z.2.2)) by fun_prop)
  have v := (values_cont.comp (D.cont.prodMk H.cont)).comp
    (show Continuous (fun z : (ℝ × Space) × Species.Momentum => z.1) by fun_prop)
  exact a.clm_apply ((continuous_const.prodMk
    ((c.comp continuous_snd).prodMk continuous_const)).add
      ((k.comp continuous_snd).clm_apply v))

theorem streamAt_lab (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (j : Test φ) (D H : Field) (A b : ℝ) :
    LabTest (tube A b) (streamAt m q φ (Function.uncurry D.val) (Function.uncurry H.val)) := by
  obtain ⟨M,c⟩ := streaming_growth pm q d j.supp
  refine ⟨(streamAt_cont pm q d D H).measurable,fun x => (c x.1).slot x.2 _,fun _ => ?_⟩
  refine ⟨|M * (1 + max D.bound H.bound)|,abs_nonneg _,
    ae_of_all _ fun x y _ => ?_⟩
  refine ((c x.1).size x.2 _ y).trans (le_trans ?_ (le_abs_self _))
  rw [values_norm]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (max_le_max (D.size _ _) (H.size _ _)) _) (c x.1).nonneg

def reading (m q : Fin 6 → ℝ) (φ : Weight) (X Y : ℝ × Space → Space)
    (v : ℝ × Space → Cell) (x : ℝ × Space) :=
  integralTest (streamAt m q φ X Y x) (v x)

def density (L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ) (x : ℝ × Space) :=
  stateAt L g x.1 x.2

def slicesAt (τ : ℕ → ℝ) (L : ℝ) (F : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (z : ℕ → ℕ) (n : ℕ) (x : ℝ × Space) :=
  lab τ L F (fun _ => 0) z n x.1 x.2

theorem reading_meas (w : Sample τ f S L C (fun _ => 0) s P F z g)
    (ha : A < S) (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (d : ∀ i, ContDiff ℝ 1 (φ i)) (j : Test φ) (D H : Field) (b : ℝ) (n : ℕ) :
    AEStronglyMeasurable (reading m q φ (Function.uncurry D.val) (Function.uncurry H.val)
      (slicesAt τ L F z n)) (tube A b) := by
  have a := tube_region w ha b
  exact (streamAt_lab pm q d j D H A b).measured_stop (a.seq n)
    ((a.states.1 n).mono fun _ h => h.support)

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
