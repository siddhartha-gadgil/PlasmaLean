/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMotion
public import PlasmaLean.Design.CircularWallBulkLimit
public import PlasmaLean.Design.CircularWallBalanced

/-! # Two moving sheets in the subtracted energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem motion_energy (i : CurvedFace) {C : ℝ} (pc : 0 < C) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (o : CurvedFace) (L h : ℝ), 0 < L → 0 < h → h < d →
    ∃ e K : ℝ, 0 < e ∧ 0 < K ∧
    ∀ (m : i.Motion) (n : o.Motion) (r E P : ℝ) (bulk : ℝ → ℝ),
    0 < r → r < e → 0 ≤ E → 0 ≤ P →
    Tendsto (fun s => bulk s / s^2) (𝓝[≠] 0) (𝓝 (E+P)) →
    let f := i.density m.displacement
    let g := o.density n.displacement
    o.Pairings g L E 0 r → i.Pairings f C E (o.mass g) h →
    let Δ := fun s => bulk s + m.work s + n.work s
    ∃ W : ℝ, Tendsto (fun s => Δ s / s^2) (𝓝[≠] 0) (𝓝 W) ∧
      E/2 + P ≤ W ∧
      halfCost (i.coefficients f) + halfCost (o.coefficients g) ≤ K*W ∧
      (0 < E + P → ∀ᶠ s in 𝓝[≠] (0:ℝ), (E/4+P/2)*s^2 < Δ s) := by
  obtain ⟨d,pd,get⟩ := curved_energy i pc
  refine ⟨d,pd,?_⟩
  intro o L h pl ph hd
  obtain ⟨e,K,pe,pk,go⟩ := get o L h pl ph hd
  refine ⟨e,K,pe,pk,?_⟩
  intro m n r E P bulk pr re he hp lim f g out inside Δ
  obtain ⟨low,cost⟩ := go m.displacement n.displacement r E P pr re he hp out inside
  let W := E+P+i.term m.displacement+o.term n.displacement
  have lt : Tendsto (fun s => Δ s / s^2) (𝓝[≠] 0) (𝓝 W) := by
    simpa only [Δ,add_div] using (lim.add m.limit).add n.limit
  refine ⟨W,lt,low,cost,?_⟩
  intro pos
  have small : E/4+P/2 < W := by unfold W; linarith
  filter_upwards [self_mem_nhdsWithin,lt.eventually (lt_mem_nhds small)] with s hs hs'
  exact (lt_div_iff₀ (sq_pos_of_ne_zero (show s ≠ 0 from hs))).mp hs'

end Persist

end PlasmaLean.Circular.Construction.Flow
