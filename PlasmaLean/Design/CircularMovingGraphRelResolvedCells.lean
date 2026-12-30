/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRadial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPhaseLimit
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicCell

/-! # Isotropic comparison on every local limit of prepared data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}
variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
    {h : ∀ i, Measurable (rate i)}
variable {S : Space → Space →ₗ[ℝ] Space}
   {u : Mollifier.Traces v} {J : Mollifier.Gaps u} {Rₘ C K D : ℝ}

open Mollifier

theorem Profile.continuous (a : Profile J x e w Λ Rₘ C K D S) :
    Continuous (launch x e (J.state w Λ S)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have first : Continuous (fun y : Flight.Species.Phase => (y.1,y.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have second : Continuous (fun y : Flight.Species.Phase => y.2.1) :=
    continuous_fst.comp continuous_snd
  have c := (a.data.smooth p.2.1).smooth.continuous.comp first
  exact c.continuousAt.congr ((second.continuousAt.eventually
    (isOpen_discrete {_} |>.mem_nhds rfl)).mono fun y b => by
      change launch x e _ (y.1,p.2.1,y.2.2) = launch x e _ (y.1,y.2.1,y.2.2)
      rw [show y.2.1 = p.2.1 from b])

theorem Family.limits (a : Family J x e K₀ 10)
    (pe : 0 < e) (ql : a.Q ≤ L) (hi : Rel.Collision.A+7000 ≤ F) :
    a.Limits L F hi := by
  intro w Λ S pw pl _ broad thin corr d φ mono b
  obtain ⟨m,ψ,strong,lim⟩ :=
    means_subseq J (w:=w ∘ φ) (fun n => pw _) (Λ ∘ φ) b
  let σ := φ ∘ ψ
  have t : Tendsto σ atTop atTop := (mono.comp strong).tendsto_atTop
  obtain ⟨f,sm,inv,cap,box,init⟩ := radial_seed
    (w:=w ∘ σ) (Λ:=Λ ∘ σ) (S:=S ∘ σ) (b:=b ∘ ψ)
    (fun n => pw _) (fun n => pl _) (broad.comp t) (thin.comp t)
    (fun n => corr _) (fun n => d (σ n)) lim a.positive.2.1 pe
  obtain ⟨ck,r,_,_,_,p,_,q,_⟩ := a.compatible
  obtain ⟨src⟩ := a.source F hi
  obtain ⟨Y,V,cell,start,off⟩ := Isotropic.reference v.a f sm inv
    (fun y hy => cap y fun h => hy (closedBall_subset_closedBall (r.trans q) h))
    (fun y => (box y).trans ck) (p.le.trans q) ql a.box hi src
  refine ⟨ψ,Y,V,strong,cell,off,?_⟩
  apply phase_limit (b ∘ ψ) (H:=fun n =>
    launch x e (J.state (w (σ n)) (Λ (σ n)) (S (σ n)))) (A:=a.C*a.K) (P₀:=a.Rₘ)
    (fun n => (d (σ n)).data.law) (fun n => (d (σ n)).continuous)
    (fun n => (d (σ n)).data.cap) (fun n p h => ((d (σ n)).data.support p h).2)
  intro y i p
  rw [start]
  exact init y (i,p)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
