/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceWeak

/-! # A selected physical winding before choosing any launch or collision law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval RealInnerProductSpace ContDiff
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open Fields.QSRank Bath.Burn.Rel
open Burn.Operating Bath.Burn Bath.Burn.Rel.Kernel
open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Matched.Resolved.Onset.Sensor.Collar
namespace Signal


theorem active_kinetic (a : Preparation) (ha : a.Sharp) (μ τ b : ℝ)
    (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    WeakCoilFamily μ 512696.52288 461426.870592 τ (Observed (KineticWall a μ b)) := by
  obtain ⟨C,hc,hd⟩ := variational_wall_choice hp (p:=512696.52288) (q:=461426.870592)
    (by norm_num) (by norm_num) pb
  refine active_weak μ _ _ τ hp (by norm_num) (by norm_num) pt hc ?_
  intro i o l U V D K pl r m cp inside
  obtain ⟨E,near,ok⟩ := hd pl r m cp inside
  refine ⟨E,near,?_⟩
  intro j x y A B G F v H e xi yo pr
  obtain ⟨i',o',S,L,M,W,Ψ,J,d,β,dyn,path⟩ := ok v H e xi yo pr
  refine ⟨i',o',S,L,M,W,Ψ,J,d,β,dyn,path,?_⟩
  intro c z w
  exact ⟨AtPressure.reacting z w v H pr,fun _ p =>
    Cuts.SI.test ((Cuts.wall_tested d p).pair ha z w) d.wall.op⟩

theorem active_complete (a : Preparation) (ha : a.Sharp) (μ τ b : ℝ)
    (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    WeakCoilFamily μ 512696.52288 461426.870592 τ (Observed (CompleteWall a μ b)) := by
  refine (active_kinetic a ha μ τ b hp pt pb).with_cap.finite_energy.incident.mono ?_
  intro K l j A B D E v H g
  obtain ⟨⟨⟨⟨z,act⟩,bd⟩,m⟩,cH,dH⟩ := g
  have k := z
  obtain ⟨i,o,U,V,Z,W,Ψ,J,w,_⟩ := k
  have h : ControlledWall a μ b v H :=
    ⟨z,fun {_} x y e => (unif_burn v w m x y e 1 zero_lt_one).controlled 10 (by norm_num)⟩
  refine ⟨⟨h,m,cH,dH,bd,?_⟩,act⟩
  obtain ⟨C,b₀⟩ := bd
  exact fun {_} x y e => (h.2 x y e).complete (by norm_num) le_rfl w b₀ m cH dH

theorem active_canonical (a : Preparation) (ha : a.Sharp) (τ b : ℝ)
    (pt : 0 < τ) (pb : 0 < b) :
    WeakCoilFamily pulsePermeability 512696.52288 461426.870592 τ
      (Observed (CanonicalWall a b)) := by
  refine (active_complete a ha _ τ b pulsePermeability_pos pt pb).mono ?_
  intro _ _ _ _ _ _ _ v H g
  exact ⟨QuantifiedWall.canonical ha (OperatingWall.quantified ha (operating_wall g.1)),g.2⟩

end Signal

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
