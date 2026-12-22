/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeData
public import PlasmaLean.Design.CircularWallActionGraph
public import PlasmaLean.Design.CircularWallActionHit

/-! # Intersection on the action band of a canonical tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries



open Persist

theorem CanonicalTube.action_band {P : Angles → Angles} {F : Plane → Plane}
    {α w N J R r l H b σ d η : ℝ} (h : CanonicalTube P F α w N J R) (pw : 0 < w)
    (af : AnalyticOnNhd ℝ F (band (fun _ => 0) r))
    (ar : Preserves (band (fun _ => 0) r) F (fun _ => 1)) (le : l ≤ r)
    (safe : MapsTo F (band (fun _ => 0) l) (band (fun _ => 0) r))
    (small : H+d < l) (sm : d ≤ 1/4) (pb : 0 < wallWidth b σ) :
    WallHit P F α η H b σ d := by
  have df : degree F := by
    intro x
    have eq := h.deg (embedPoint x)
    have add (q : Plane) : embedPoint q + ((2*π,0) : Angles) =
        embedPoint (q+((2*π,0):Plane)) := by simp [embedPoint]
    rw [add,h.agree,h.agree,add] at eq
    simpa [embedPoint,Prod.ext_iff] using congrArg (fun p : Angles => (p.1.re,p.2.re)) eq
  have inv (t : ℝ) : (F (t,0)).2 = 0 := by
    have e := (h.agree (t,0)).symm
    simpa [embedPoint,h.eq t (by simpa using pw),Prod.ext_iff] using congrArg Prod.snd e
  intro β _ a ha X v trial
  obtain ⟨cy,dy,act,py,pz⟩ := trial.action_graph pb sm h.agree
  refine action_hit af df ar inv le safe cy dy ?_ py pz
  intro t
  apply abs_lt.mpr
  constructor <;> linarith [ha.1,ha.2,(abs_le.mp (act t)).1,(abs_le.mp (act t)).2]

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
