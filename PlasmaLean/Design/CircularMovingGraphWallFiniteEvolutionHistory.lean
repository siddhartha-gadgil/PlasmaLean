/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionMass

/-! # The material histories select the component of the identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

variable {V : Space → Space} {f g : Label} {Φ : Space ≃ₜ Space}

theorem cancel (T Φ : Space ≃ₜ Space) : (T.trans Φ.symm).trans Φ = T :=
  Homeomorph.ext fun x => Φ.apply_symm_apply (T x)

include u

theorem history (h : MotionOn v W m I) (ki : IsCompact I) (k : IsPreconnected I)
    (hs : 0 ∈ I) (ht : t ∈ I) (a : Launch m)
    (graph : Graphs i o Ψ W f g (m.gap t))
    (w : Motion i o Ψ W f g V Φ) (z : Size V (1/4)) :
    Chain.Compared (core v.R v.z) ((m.inner t).trans Φ.symm) ∧
    Chain.Compared (core v.S v.w \ core v.R v.z) ((m.shell t).trans Φ.symm) := by
  have p : Relative.Small W Φ := ⟨V,w.map,w.smooth,z,w.wall.supp⟩
  have first : EqOn Φ (m.gap t) (range (torusMap v.R v.z)) := by
    rw [← u.first]
    rintro _ ⟨q,rfl⟩
    rw [w.map.chart,w.inner,graph.inner]
  have last : EqOn Φ (m.gap t) (range (torusMap v.S v.w)) := by
    rw [← u.last]
    rintro _ ⟨q,rfl⟩
    rw [w.map.chart,w.outer,graph.outer]
  have inner : Chain.Keeps (core v.R v.z) Φ (m.gap t) :=
    fun _ hx _ hr => (Relative.component p graph.small first hr).mpr hx
  have shell : Chain.Keeps (core v.S v.w \ core v.R v.z) Φ (m.gap t) :=
    fun _ hx _ hr => ⟨(Relative.component p graph.small last hr).mpr hx.1,
      mt (Relative.component p graph.small first hr).mp hx.2⟩
  have a₁ := (Endpoint.inner_retreat i u.ref.oi u.ref.dom.ci).move u.reg
  have a₂ := (Endpoint.middle_retreat i o u.ref.oi u.ref.oo u.ref.nest u.ref.dom.co).move u.reg
  rw [u.inner] at a₁
  rw [image_sdiff Ψ.injective,u.outer,u.inner] at a₂
  obtain ⟨eq₁,eq₂,_⟩ := graph.compatible u w z

  exact ⟨Chain.compare a₁ (inner_side v).cp ki k hs ht h.gap h.inner h.chart
      a.1 a.2.2 h.coreImage (h.corePos t ht) w.map graph.small inner eq₁,
    Chain.compare a₂ (middle_side u).cp ki k hs ht h.gap h.shell h.chart
      a.2.1 a.2.2 h.shellImage (h.shellPos t ht) w.map graph.small shell (by
        rw [image_sdiff (m.gap t).injective,image_sdiff Φ.injective,eq₁,eq₂])⟩

theorem bound (h : MotionOn v W m I) (ki : IsCompact I) (k : IsPreconnected I)
    (hs : 0 ∈ I) (ht : t ∈ I) (a : Launch m)
    (graph : Graphs i o Ψ W f g (m.gap t))
    (w : Motion i o Ψ W f g V Φ) (z : Size V (1/4))
    (bd : TrialBound v H V μ p q W f g i o C)
    (y : Allowed (W \ core v.S v.w) (m.gap t) (H+v.correction.Y) Y)
    (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) (pg : 1 < γ) :
    Controls v i o W μ p q C f g (m.inner t) (m.shell t)
      (potential v W μ p q γ (m.gap t) (m.inner t) (m.shell t) Y - base v H W μ p q γ) := by
  obtain ⟨l,r⟩ := history u h ki k hs ht a graph w z
  obtain ⟨_,outer,test⟩ := graph.compatible u w z
  have e := Chain.control u l r w bd (test Y y) pm pp pq pg
  rw [cancel,cancel] at e
  unfold potential
  rw [outer]
  exact e

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
