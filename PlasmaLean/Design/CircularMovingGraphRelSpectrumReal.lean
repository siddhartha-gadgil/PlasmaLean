/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumSlice

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

open Average (Spacetime jumps)

def slab (T : ℝ) : Set Spacetime := {x | x.fst ∈ Ioo 0 T}

section
variable {Q₁ Q₂ : Flight.Field} (w₀ : KineticPath a h m pm p Q₁ Q₂ δ x₀ f)

include w₀ in
theorem KineticPath.real_slices (i : Fin 6)
    {b : Spacetime → ℝ} {ψ : Space → ℝ} (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ)
    (cb : HasCompactSupport b) (cp : HasCompactSupport ψ) (sub : tsupport b ⊆ slab T) :
    (∫ t in (0:ℝ)..T,
      (slice i (a.spatial t (f t) - ρ • f t) (fun z => b (spacetime (t,z)) * ψ z.2) +
       slice i (f t) (fun z => b (spacetime (t,z)) * jumps (rate i) δ ψ z.2)) +
       slice i (f t) (fun z =>
         b (spacetime (t,z)) * fderiv ℝ ψ z.2 (Flight.force (m i) (q i)
           Q₁ Q₂ t z).2 +
         ψ z.2 * fderiv ℝ b (spacetime (t,z)) (Average.drift (m i) z.2))) = 0 := by
  have smooth := separated_smooth i c d
  have compact := separated_compact i cb cp
  have zero (t : ℝ) (o : t ∉ Ioo 0 T) (j : Fin 6) (y : Point) : separated i b ψ j (t,y) = 0 := by
    have e := image_eq_zero_of_notMem_tsupport (f:=b) (x:=spacetime (t,y))
      (fun e => o (sub e))
    unfold separated
    split <;> simp [e]
  have w : Test (separated i b ψ) := ⟨fun j => (smooth j).continuous,compact⟩
  have l := stream_test m q Q₁ Q₂ smooth compact pm
  refine Eq.trans ?_ (w₀.interior_test smooth compact (zero 0 (by simp)) (zero T (by simp)))
  apply intervalIntegral.integral_congr
  intro t _
  symm
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (moment_slice i (w.evaluable _ _) ?_) (moment_slice i (w.rot_int h _ _ _) ?_))
    (moment_slice i (l.evaluable _ _) ?_)
  · intro j x v
    unfold separated
    split <;> rfl
  · intro j x v
    exact separated_rotate i rate δ j _
  intro j x v
  exact separated_stream i m q _ _ c d j _

end

include r in
theorem real_slices (i : Fin 6)
    {b : Spacetime → ℝ} {ψ : Space → ℝ} (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ)
    (cb : HasCompactSupport b) (cp : HasCompactSupport ψ) (sub : tsupport b ⊆ slab T) :
    (∫ t in (0:ℝ)..T,
      (slice i (a.spatial t (f t) - ρ • f t) (fun z => b (spacetime (t,z)) * ψ z.2) +
       slice i (f t) (fun z => b (spacetime (t,z)) * jumps (rate i) δ ψ z.2)) +
       slice i (f t) (fun z =>
         b (spacetime (t,z)) * fderiv ℝ ψ z.2 (Flight.force (m i) (q i)
           (E k p u) (B k p D u) t z).2 +
         ψ z.2 * fderiv ℝ b (spacetime (t,z)) (Average.drift (m i) z.2))) = 0 :=
  r.kineticPath.real_slices i c d cb cp sub

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
