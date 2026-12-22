/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpGeometry

/-! # Realizing the signed current branch with controlled scalar potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def InverseControl (A : Label) (s : ℝ) :=
  ∃ X : Angular, AnalyticOnNhd ℂ X (strip s) ∧ RealTrace X ∧
    (∀ z, slice X (A z,z.2) = z.1) ∧ (∀ z, A (slice X z,z.2) = z.1) ∧
    ∀ z ∈ strip s, ‖X z - z.1‖ ≤ 1 ∧ ‖fderiv ℂ X z‖ ≤ 2

theorem Controlled.inverse_control {H V : Ham} {ω β : ℝ} {g : TiltGraph H V (1/2) 2 ω β}
    {s L E : ℝ} {W₀ : Angular} (ctl : Controlled g s L E Prod.fst W₀)
    (ps : 0 < s) (sm : E ≤ 1/2) : InverseControl g.A (s/2) := by
  obtain ⟨X,_,ax,_,rx,_,xa,ax',_,bd⟩ := ctl
  have sub : strip (s/2) ⊆ strip s :=
    fun _ hz => ⟨hz.1.trans_le (half_le_self ps.le),hz.2.trans_le (half_le_self ps.le)⟩
  refine ⟨X,fun z hz => ax z (sub hz),rx,xa,ax',?_⟩
  intro z hz
  obtain ⟨a,_,b,_⟩ := bd z (sub hz)
  rw [dist_eq_norm] at a b
  have fst : ‖fderiv ℂ (Prod.fst : Angles → ℂ) z‖ ≤ 1 := by
    change ‖fderiv ℂ (ContinuousLinearMap.fst ℂ ℂ ℂ) z‖ ≤ 1
    rw [(ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using norm_fst_le v
  exact ⟨a.trans (by linarith),(norm_le_norm_sub_add _ _).trans ((add_le_add b fst).trans (by linarith))⟩

namespace ImmersedSeed
variable {K B : Map3} {ω γ : ℝ} (h : ImmersedSeed K B ω)

include h in
theorem center_band (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) :
    ∃ W : Angular, slice W = h.F ∧ ∃ σ : ℝ, 0 < σ ∧ AnalyticOnNhd ℂ W (strip σ) ∧
    ∃ r s L D c C : ℝ, 0 < r ∧ 0 < s ∧ 0 < D ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, D*u^2/2 < σ/8 ∧ ∃ x ∈ retained γ 3, |x| ≤ |ω|+1 ∧ u^2 < |x-ω| ∧ |x-ω| < 2*u^2 ∧
        0 < ω*(x-ω) ∧ ∃ b : ℝ, 0 < ω*b ∧ c*u^2 < |b| ∧ |b| < C*u^2 ∧
        ∃ a : WindingTrace K B (u^3) x r b, PotentialControl a.F W s L (D*u^2) x ∧ InverseControl a.A s := by
  obtain ⟨a,eq,σ,pσ,an,_⟩ := h.scaled_surface
  obtain ⟨r,s,L,D,c,C,pr,ps,pD,pc,pC,good⟩ := a.scaled_band pg lg ha
  refine ⟨a.l.W,eq,σ,pσ,an,r,s/2,L,D,c,C,pr,half_pos ps,pD,pc,pC,?_⟩
  have small : ∀ᶠ u : ℝ in 𝓝[>] 0, D*u^2 < min (min (σ/4) (s/4)) (1/2) :=
    (show Continuous (fun u : ℝ => D*u^2) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simp [pσ,ps] : D*(0:ℝ)^2 < min (min (σ/4) (s/4)) (1/2)))
  have tiny : ∀ᶠ u : ℝ in 𝓝[>] 0, 2*u^2 < 1 :=
    (show Continuous (fun u : ℝ => 2*u^2) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by norm_num : 2*(0:ℝ)^2 < 1))
  filter_upwards [small,tiny,good] with u h1 h2 hu
  simp only [lt_min_iff] at h1
  obtain ⟨x,mx,lo,hi,sg,b,bg,bl,bh,G,tr,af,aa,ctl⟩ := hu
  refine ⟨by linarith [h1.1.1],x,mx,?_,lo,hi,sg,b,bg,bl,bh,?_⟩
  · linarith [abs_sub_abs_le_abs_sub x ω]
  let m : PlasmaLean.Circular.Construction.Flow.Persist.MarkedSeed K B ω 0 := ⟨h.ak,h.imm,h.kx,h.ku,h.F,h.c,h.af,
    fun x y => by simp [h.fx],h.fu,h.vel,h.pot⟩
  obtain ⟨A,e,k⟩ := AffineSurface.realizeWithLabels m tr af aa
  refine ⟨A,?_⟩
  rw [e,k]
  exact ⟨ctl.potential ps (by linarith [h1.1.2]) h1.2.le,ctl.inverse_control ps h1.2.le⟩

end ImmersedSeed

end PlasmaLean.Circular.CoilControl.Newton

namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Metric CoilControl

def CenterBranch (K : Map3) (B : Space → Space) (ω γ s : ℝ) :=
  ∃ r c C δ D : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < D ∧
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ x ∈ retained γ 3, u^2 < |x-ω| ∧ |x-ω| < 2*u^2 ∧
      0 < ω*(x-ω) ∧ ∃ b : ℝ, 0 < ω*b ∧ c*u^2 < |b| ∧ |b| < C*u^2 ∧
      ∃ (a : WindingTrace K (B ∘ K) (u^3) x r b) (V : Space → Space),
        InverseControl a.A s ∧ VacuumField (thickening δ (range K)) V ∧ (∀ y, V (K y) = a.X y) ∧
        ∀ p ∈ thickening δ (range K), ‖V p - B p‖ ≤ u^2*D ∧
          ‖fderiv ℝ V p - fderiv ℝ B p‖ ≤ u^2*D

theorem uniform_center_branch {R z : ℝ → ℝ → ℝ} {ω γ : ℝ} {B : Space → Space} {U : Set Space}
    (emb : EmbeddedTorus R z) (vac : VacuumField U B) (sub : range (torusMap R z) ⊆ U)
    (seed : ImmersedSeed (torusMap R z) (B ∘ torusMap R z) ω)
    (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1) :
    ∃ s : ℝ, 0 < s ∧ CenterBranch (torusMap R z) B ω γ s := by
  obtain ⟨W,eq,σ,pσ,an,r,s,L,D,c,C,pr,ps,pD,pc,pC,good⟩ := seed.center_band pg lg ha
  obtain ⟨ε,pε,all⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp good
  let I := ↥(Ioo (0:ℝ) ε)
  let e (i : I) := (i.val)^2
  have pe (i : I) : 0 < e i := sq_pos_of_pos i.property.1
  have get (i : I) := (all i.property).2
  choose x mx cap lo hi sg b bg bl bh A ctrl inv using get
  obtain ⟨Z,bound,sl⟩ := PotentialControl.uniform ctrl an pσ ps pD pe
    (fun i => (all i.property).1) cap
  rw [eq] at sl
  obtain ⟨δ,N,pδ,pN,V,v,val,bd⟩ := Cauchy.uniform_winding emb vac sub seed A e
    (fun i => (pe i).ne') (uniform_trace_gradient seed A e bound sl)
  refine ⟨s,ps,r,c,C,δ,N,pr,pc,pC,pδ,pN,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε from pε)] with u hu
  let i : I := ⟨u,hu⟩
  refine ⟨x i,mx i,lo i,hi i,sg i,b i,bg i,bl i,bh i,A i,V i,inv i,v i,fun y => val y i,?_⟩
  intro p hp
  simpa only [abs_of_pos (pe i)] using bd p hp i

end PlasmaLean.Circular.Construction.Flow
