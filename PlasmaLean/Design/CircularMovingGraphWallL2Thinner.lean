/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2AllTraces
public import PlasmaLean.Design.CircularMovingGraphAuditWeights

/-! # The wall estimate for every sufficiently thin parallel vessel

A closed test for the larger vacuum shell restricts to one on the smaller
shell. Extension by zero therefore preserves the weak flux law, without
a trace assumption on the perturbation at the wall. It also preserves the
magnetic energy. The trace estimate for one vessel gives the very same
estimate on every smaller vessel around the fixed reference faces.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.WallL2

open Set Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Fields.QSRank
open PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace

variable {A B : Map3} {X Y Z F G J : Space → Space}
  {P Q W W' : Set Space} {f g : Label} {i o : CurvedFace} {l C a₀ : ℝ}

/-- The weak outer flux equation is compatible with zero extension.
Both the plasma variations and the exterior energy are unchanged. -/
theorem Flux.extend_vessel (h : Flux A B X Y Z P Q W f g F G J)
    (m : MeasurableSet W) (inc : W ⊆ W') :
    Flux A B X Y Z P Q W' f g F G (W.indicator J) ∧
      magnetic P Q W' F G (W.indicator J) = magnetic P Q W F G J := by
  have cut : (W' \ closure Q) ∩ W = W \ closure Q := by
    ext x
    exact ⟨fun u => ⟨u.2,u.1.2⟩,fun u => ⟨⟨inc u.1,u.2⟩,u.1⟩⟩
  refine ⟨⟨h.core,h.shell,?_,h.first,h.middle,?_⟩,?_⟩
  · rw [memLp_indicator_iff_restrict m.nullMeasurableSet,Measure.restrict_restrict m,
      inter_comm,cut]
    exact h.exterior
  · intro T test
    have eq : (fun x => ⟪W.indicator J x,T x⟫) = W.indicator (fun x => ⟪J x,T x⟫) := by
      funext x
      by_cases hx : x ∈ W <;> simp [hx]
    rw [eq,setIntegral_indicator m,cut]
    obtain ⟨U,op,sub,c,e⟩ := test
    exact h.last T ⟨U,op,(closure_mono (sdiff_subset_sdiff_left inc)).trans sub,c,e⟩
  · have eq : (fun x => ‖W.indicator J x‖^2) = W.indicator (fun x => ‖J x‖^2) := by
      funext x
      by_cases hx : x ∈ W <;> simp [hx]
    unfold magnetic Load.energy
    rw [eq,setIntegral_indicator m,cut]

/-- The fixed-vessel estimate passes to measurable subvessels with the
same curvature and half-order estimates. The proof keeps the same open
neighbourhood of trace and motion data. -/
theorem AllTraces.mono (h : AllTraces i o l W' C) (m : MeasurableSet W) (inc : W ⊆ W') :
    AllTraces i o l W C := by
  obtain ⟨ε,pos,run⟩ := h
  refine ⟨ε,pos,?_⟩
  intro Ψ X Y Z move inner outer f g F G J hf hg flux
  have large : Move Ψ W' ε :=
    ⟨move.smooth,fun x hx => move.fixed x (fun hx' => hx (inc hx')),move.close,move.second⟩
  obtain ⟨extJ,energy⟩ := flux.extend_vessel m inc
  have bound := run Ψ X Y Z large inner outer hf hg extJ
  rwa [energy] at bound

/-- Every smaller positive wall offset works for the same reference
faces, field scale and constant. This applies to the selected vessel in
the finite-coil theorem itself. -/
theorem AllTraces.thinner (h : AllTraces i o l W C)
    (eq : W = thickening a₀ (closure (core o.R o.z))) :
    ∀ a ∈ Ioo (0:ℝ) a₀, AllTraces i o l (thickening a (closure (core o.R o.z))) C := by
  subst W
  exact fun _ ha => h.mono isOpen_thickening.measurableSet (thickening_mono ha.2.le _)

/-- For a fixed inner reference, choose the annular neighbourhood before
the outer configuration. After that configuration is fixed, every
sufficiently small positive offset gives the wall estimate. The same
constant can be used throughout this interval. -/
theorem all_thin (i : CurvedFace) (l : ℝ) (oi : i.Outward (core i.R i.z)) (pl : 0 < l) :
    ∃ N : Set Space, IsOpen N ∧ range i.toTestFace.map ⊆ N ∧
      ∀ {o : CurvedFace} {μ p q : ℝ} {U V D : Set Space},
      ReferenceStack i o l μ p q U V D → closure (core o.R o.z) \ core i.R i.z ⊆ N →
      ∀ b > (0:ℝ), ∃ a₀ ∈ Ioo (0:ℝ) b, ∃ C > (0:ℝ),
      ∀ a ∈ Ioo (0:ℝ) a₀, AllTraces i o l (thickening a (closure (core o.R o.z))) C := by
  obtain ⟨M,pm,bounds,_⟩ := strict_weights
  obtain ⟨N,op,sub,narrow⟩ := narrow_wall M (fun i l _ => pm i l) i l oi pl
  refine ⟨N,op,sub,?_⟩
  intro o μ p q U V D r near b pb
  have inc := (self_subset_thickening one_pos (closure (core o.R o.z))).trans
    (thickening_subset_interior_cthickening 1 _)
  obtain ⟨W,a₀,δ,C,ha,eq,u,pδ,pC,s⟩ :=
    (narrow o near).buffer r r.dom.co.cthickening inc pb
  exact ⟨a₀,ha,C,pC,(all_traces r u s pδ pl (bounds i l r.pi) (bounds o l r.po)).thinner eq⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.WallL2
