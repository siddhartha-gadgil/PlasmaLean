/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleSplit

/-! # Joint angular jump threshold on a compact annulus -/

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

variable {m α ρ D r R M N ε : ℝ} {χ : ℝ → ℝ} {ℓ : Space → Space}
    {a : Space → Space → ℝ} {f : Response} {w : Ray} {p : Space} {ξ : ℝ}

open Rel.Collision
namespace Scale

theorem remap {U : ℝ → Space → Space → ℝ}
    (s : ContDiff ℝ ∞ (fun z : ℝ × Space × Space => U z.1 z.2.1 z.2.2)) :
    ContDiff ℝ 2 (Function.uncurry (fun x : ℝ × Space => U x.1 x.2)) :=
  (s.of_le (by simp : (2:WithTop ℕ∞) ≤ (∞:WithTop ℕ∞))).comp
    (show ContDiff ℝ 2 (fun z : (ℝ × Space) × Space => (z.1.1,z.1.2,z.2))
      from contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))


/-- One jump size threshold controls all angles, all shifts and all momenta
in the annulus for both the initial and the transported test. -/
theorem threshold (g : ℝ → Space → Space → ℝ)
    (e : ContDiff ℝ 2 (Function.uncurry (fun x : ℝ × Space => g x.1 x.2)))
    (ha : 0 ≤ α) (cut : Cut χ ρ D) (sa : ContDiff ℝ 2 (Function.uncurry a)) (S L : ℝ) :
    ∃ h > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) h, ∀ (w : Ray) (p : Space),
    ‖p‖ ∈ Icc ρ L →
    |AngleTest.operator (a w) p (ν α p) δ - ν α p*AngleTest.lap (a w) p| ≤ 1 ∧
    ∀ ξ ∈ Icc (0:ℝ) S, |AngleTest.operator (g ξ w) p (ν α p) δ -
      ν α p*AngleTest.lap (g ξ w) p| ≤ 1 := by
  let F := fun x : ℝ × Space => g x.1 x.2
  have b := isCompact_sphere (0:Space) 1
  obtain ⟨i,q,u⟩ := operator_uniform a _ b (L:=L) cut.pos ha
    (fun _ _ _ _ => sa.contDiffAt) 1 zero_lt_one
  obtain ⟨j,t,v⟩ := operator_uniform F _
    ((show IsCompact (Icc (0:ℝ) S) from isCompact_Icc).prod b) (L:=L) cut.pos ha
    (fun _ _ _ _ => e.contDiffAt) 1 zero_lt_one
  refine ⟨min i j,lt_min q t,?_⟩
  intro δ y w p l
  have x := le_min_iff.mp y.2
  exact ⟨u δ ⟨y.1,x.1⟩ _ w.property p l,
    fun ξ k => v δ ⟨y.1,x.2⟩ (ξ,w) ⟨k,w.property⟩ p l⟩

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
