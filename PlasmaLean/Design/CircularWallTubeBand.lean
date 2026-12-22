/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeTrial

/-! # A single canonical tube supplies the entire band of trials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist

theorem CanonicalTube.band_data {P : Angles → Angles} {F : Plane → Plane}
    {α η w N J R H d ε s b σ : ℝ} (h : CanonicalTube P F α w N J R)
    (hs : 0 < s) (su : s ≤ 1) (ls : s < b) (p : 0 < σ) (u : σ ≤ 1)
    (fit : wallWidth b σ+6*σ ≤ w) (pe : 0 < ε) (sm : ε ≤ 1/4)
    (pd : 0 < d) (ph : 0 < H) (de : 2*d ≤ ε) (dr : 3*d ≤ R) (hd : H ≤ d) :
    WallBand P α η H (N^4) ε s b σ J R d := by
  have hn := h.pn
  have big := hn.trans (le_self_pow₀ (by linarith : 1 ≤ N) (by norm_num : 4 ≠ 0))
  have eq := fun z (hz : |Complex.im z| < wallWidth b σ+6*σ) => h.eq z (hz.trans_le fit)
  have per : Periods P (flatLaunch 0) (fun _ => 1) :=
    ⟨fun z => by simp [flatLaunch,Prod.mk_add_mk],h.deg,fun _ => rfl⟩
  have tr := flat_translated (β := α) (d := 0) eq per (by simp)
  refine ⟨ph,big,pe.le,sm,hs,su,ls,p,u,pd,by linarith,dr,eq,
    ⟨_,h.trial (by unfold wallWidth; linarith) fit sm pe.le (by simp; linarith) tr⟩,?_⟩
  intro β _ r nr A q t E lo hi x
  exact ⟨_,h.trial (by linarith) (hi.trans fit) sm de
    (by rw [abs_of_nonneg nr.1]; linarith [nr.2]) x⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
