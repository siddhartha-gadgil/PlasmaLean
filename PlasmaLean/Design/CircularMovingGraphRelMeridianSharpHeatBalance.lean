/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatProduct

/-! # Exact subinterval identity for the time representative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable {G : Fin 6 → Average.Spacetime → Space → ℝ} {Z : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {Y : ℝ → MaxwellGroup.State}
    {rate₀ : Fin 6 → ℝ → ℝ} {P : ℝ}

def measured (f : ℝ → Space → Cell) (φ : Weight) (t : ℝ) :=
  ∫ x, integralTest (cellTest φ (WithLp.toLp 2 (t,x))) (f t x)

def reactions (d : Calibrated) (par : Parameters) (f : ℝ → Space → Cell)
    (φ : Weight) (t : ℝ) :=
  ∫ x, ∫ p, rawLaw d par (f t x) p * cellTest φ (WithLp.toLp 2 (t,x)) p ∂Species.μ

def diffusion (rate₀ : Fin 6 → ℝ → ℝ) (f : ℝ → Space → Cell) (φ : Weight) (t : ℝ) (x : Space) :=
  cellLap φ rate₀ (WithLp.toLp 2 (t,x)) (f t x)

def motion (ε : ℝ) (E : Space → Values) (f : ℝ → Space → Cell) (φ : Weight) (t : ℝ) (x : Space) :=
  integralTest (Transport.streaming masses (charges ε) φ t x (E x)) (f t x)

def evolution (d : Calibrated) (par : Parameters) (rate₀ : Fin 6 → ℝ → ℝ)
    (ε : ℝ) (E : ℝ → Space → Values) (f : ℝ → Space → Cell) (φ : Weight) (t : ℝ) :=
  reactions d par f φ t +
    ((∫ x, motion ε (E t) f φ t x) + ∫ x, diffusion rate₀ f φ t x)

def fields (U : MaxwellGroup.State) (H : Space → Space) (Y : ℝ → MaxwellGroup.State) (t : ℝ) :=
  Transport.pair (forced U (fun s => -Y s) t) H

theorem tested (w : WholePulse d par masses (charges ε) rate₀ 10 L P M G Z U H Y)
    (e : Every.Traces d par masses (charges ε) rate₀ 10 L P M G Z U H Y f)
    (pm : 0 ≤ M) (mh : Measurable H) (ih : IntegrableOn H (ball 0 (P+1)))
    (mr : ∀ i, Measurable (rate₀ i)) (sg : Singular L rate₀)
    (test : Test φ) (sm : ∀ j, ContDiff ℝ 2 (φ j)) :
    let F := evolution d par rate₀ ε (fields U H Y) f φ
    IntegrableOn F (Ioc 0 10) ∧
    (∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), Integrable (diffusion rate₀ f φ t)) ∧
    ∀ t ∈ Icc (0:ℝ) 10, measured f φ t = initialMoment φ Z + ∫ s in Ioc 0 t, F s := by
  let q := unrestricted d par L G φ
  let l := Every.flux masses (charges ε) L G U H Y φ
  let u (t : ℝ) (x : Space) := cellLap φ rate₀ (WithLp.toLp 2 (t,x))
    (Transport.stateAt L G t x)
  let F := fun t => q t + (l t + ∫ x, u t x)
  have j := Every.reaction w pm test
  have k := Every.stream w pm mh ih masses_pos test (fun i => (sm i).of_le (by norm_num))
  have g := (Every.angle w pm test sm mr sg (le_refl (10:ℝ))).1
  have a : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      evolution d par rate₀ ε (fields U H Y) f φ t = F t ∧ Integrable (diffusion rate₀ f φ t) := by
    filter_upwards [e.slices,g.prod_right_ae] with t v h
    have eq : diffusion rate₀ f φ t =ᵐ[volume] u t :=
      v.mono fun x r => congrArg (cellLap φ rate₀ (WithLp.toLp 2 (t,x))) r
    refine ⟨?_,h.congr eq.symm⟩
    dsimp only [evolution,F]
    rw [integral_congr_ae eq]
    congr 1
    · exact integral_congr_ae (v.mono fun x r => by
        dsimp only
        rw [r])
    congr 1
    exact integral_congr_ae (v.mono fun x r => by
      dsimp only [motion]
      rw [r]
      rfl)
  dsimp only
  have r : evolution d par rate₀ ε (fields U H Y) f φ =ᵐ[volume.restrict (Ioc 0 10)] F :=
    a.mono fun _ x => x.1
  refine ⟨(j.add (k.add g.integral_prod_left)).congr r.symm,a.mono fun _ x => x.2,?_⟩
  intro t ht
  have inc : Ioc 0 t ⊆ Ioc (0:ℝ) 10 := Ioc_subset_Ioc_right ht.2
  have o := Every.angle w pm test sm mr sg ht.2
  rw [measured,e.trace t ht φ test sm,kineticRHS,FieldData.streamField,
    intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    o.2,integral_prod _ o.1,integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inc r)]
  change _ + ((∫ s in Ioc 0 t, q s) + ∫ s in Ioc 0 t, ∫ x, u s x) + (∫ s in Ioc 0 t, l s) =
    _ + ∫ s in Ioc 0 t, (q s + (l s + ∫ x, u s x))
  have d₀ : IntegrableOn (fun s => ∫ x, u s x) (Ioc 0 t) := o.1.integral_prod_left
  have i : IntegrableOn l (Ioc 0 t) := k.mono_set inc
  have z : IntegrableOn (fun s => l s + ∫ x, u s x) (Ioc 0 t) := i.add d₀
  have n : IntegrableOn q (Ioc 0 t) := j.mono_set inc
  rw [integral_add n z,integral_add i d₀]
  ring

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
