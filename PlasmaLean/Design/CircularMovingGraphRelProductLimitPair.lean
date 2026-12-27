/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitIntegrals

/-! # The limiting signed source in the weak kinetic equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters} {K : Set Spacetime}
    {ψ : Spacetime → Species.Momentum → ℝ}
    {φ : Weight}

/-- Physical collision and control term of the limiting kinetic equation,
tested at one space-time point. -/
def paired (s : Sensors) (b : Calibrated) (P : Parameters) (L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (φ : Weight) (x : Spacetime) :=
  ∫ y, s.law b P (cellsOf L g x) y * cellTest φ x y ∂Species.μ

/-- The spatial integral of the limiting collision and control test. -/
def lawMoment (s : Sensors) (b : Calibrated) (P : Parameters) (L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (φ : Weight) (t : ℝ) :=
  ∫ x : Space, paired s b P L g φ (WithLp.toLp 2 (t,x))

/-- The limiting integrals in space and time are absolutely integrable.
They give the same value as the space-time integral on the projected
support of the kinetic test. -/
theorem law_integral (w : Sample T f S L C c s P F z g)
    (b : Calibrated) (p : 0 ≤ S) (h : Test φ) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 S), Integrable
      (fun x : Space => paired s b P L g φ (WithLp.toLp 2 (t,x)))) ∧
    IntervalIntegrable (lawMoment s b P L g φ) volume 0 S ∧
    (∫ t in (0:ℝ)..S, lawMoment s b P L g φ t) =
      ∫ x in region S φ, paired s b P L g φ x := by
  obtain ⟨m,k,j⟩ := region_bounds h S
  have : IsFiniteMeasure (volume.restrict (region S φ)) := ⟨by simpa using k⟩
  have d : IntegrableOn (paired s b P L g φ) (region S φ) :=
    ((w.regional.subset j).law b (laboratory h _)).limit
  let A := fun t x => paired s b P L g φ (WithLp.toLp 2 (t,x))
  let B := Rel.Kernel.Local.Reaction.patch (region S φ) A
  obtain ⟨a,r,y⟩ := patch_integral p m j d
    (g := A) (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  have e : ∀ᵐ t ∂volume.restrict (Ioc 0 S), A t = B t := by
    have v : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae v] with t l n
    have u : t ∈ Ioo 0 S := ⟨l.1,lt_of_le_of_ne l.2 n⟩
    funext x
    unfold B Rel.Kernel.Local.Reaction.patch
    by_cases i : WithLp.toLp 2 (t,x) ∈ region S φ
    · rw [indicator_of_mem i]
    rw [indicator_of_notMem i]
    simp [A,paired,region_off u i]
  have eq : lawMoment s b P L g φ =ᵐ[volume.restrict (Ioc 0 S)] fun t => ∫ x, B t x :=
    e.mono fun _ w => congrArg (fun v : Space → ℝ => ∫ x, v x) w
  refine ⟨?_,?_,?_⟩
  · filter_upwards [e,a] with t i l
    change Integrable (A t)
    rwa [i]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le p).mp r).congr_fun_ae eq.symm)
  rw [intervalIntegral.integral_of_le p,integral_congr_ae eq,← intervalIntegral.integral_of_le p]
  exact y

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
