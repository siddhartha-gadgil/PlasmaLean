/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltApproximation
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapOrigin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapCuts
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSpeed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltCombine
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleResult

/-! # Rate-independent retarded angular tests for both physical fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {m : Fin 6 → ℝ} {a : Symbol}

/-- First choose the low momentum budget independently of the outer
cutoff. Then choose the outer budget. Neither depends on the collision
strengths. After these strengths are given, choose the origin cutoff,
polynomial degree, time envelopes and finally the rotation step. -/
theorem admissible (pm : ∀ i, 0 < m i) (e : Smooth a) (ℓ : Fin 6 → Space → Space)
    (tr : ∀ i, Transverse (m i) (ℓ i) (normal m a i)) : Admits m a := by
  obtain ⟨D,pD,cut⟩ := cuts
  choose C pc g using fun i => (tr i).scales (pm i) D pD
  have cp (i : Fin 6) : C i ≤ ‖C‖ := (le_abs_self _).trans (norm_le_pi_norm C i)
  intro A S pa ps
  have ua := zero_lt_one.trans_le pa
  obtain ⟨r,u,v₀⟩ := speed_cap pm A
  obtain ⟨M,pM,s⟩ := approximable r u
  obtain ⟨X₀,p₀,j⟩ := origin A pa
  obtain ⟨X,_,j₁⟩ := ceiling A S (‖C‖*M) ua ps (by positivity)
  refine ⟨max X₀ X,p₀.trans (le_max_left _ _),?_⟩
  intro L
  obtain ⟨R,o,v⟩ := speed_cap pm L
  obtain ⟨N,pN,k⟩ := s R o
  obtain ⟨Y,_,j₂⟩ := ceiling (max L A) S (‖C‖*(M+N)) (lt_max_of_lt_right ua) ps
    (by positivity)
  refine ⟨max 2 Y,(by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _),?_⟩
  intro α ha
  obtain ⟨B,pB,op⟩ := operator_cube pm e ha L
  obtain ⟨ρ,pρ,hρ,J,ji,jn,jb,hj⟩ := j B pB
  obtain ⟨χ,hχ⟩ := cut ρ pρ
  obtain ⟨ε,pe,small⟩ := choose_accuracy α C ha pc pρ
  obtain ⟨f,hf⟩ := k ε pe
  have sc (i : Fin 6) := g i hχ u o pM pN pe hf (α i) (ha i)
  obtain ⟨H,lo⟩ := j₁ ha ρ pρ
  obtain ⟨G,hi⟩ := j₂ ha ρ pρ
  obtain ⟨h,ph,b,l⟩ := combine pm e ha pa pB pM pN pe pc cp v₀ v op hρ hχ sc small
    ji jn jb hj lo hi
  exact ⟨h,ph,b,J,H,G,l⟩

theorem electric_admits (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Space) :
    Admits m (electric m q e) :=
  admissible pm (electric_smooth pm q e) (fun i => electricRow (q i) e)
    (electric_transverse pm q e)

theorem magnetic_admits (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Space) :
    Admits m (magnetic m q e) :=
  admissible pm (magnetic_smooth pm q e) (fun i => magneticRow (q i) e)
    (magnetic_transverse pm q e)

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
