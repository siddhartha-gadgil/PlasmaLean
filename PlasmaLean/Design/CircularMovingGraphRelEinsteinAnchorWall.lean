/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorSimilarity

/-! # The necessary distortion bound on the same cancelling surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

open Bath.Burn.Rel
open Bath.Burn.Rel.Mild.Pulse.Spatial (magneticUnit)
open Stress PhaseData
open scoped Classical

def Distortion (A c : ℝ → ℝ → ℝ) (G : Space → Space) (L : ℝ) :=
  ∀ z : Plane, (4.6656e26*(A z.1 z.2)^2 ≤
    (‖L • G (torusMap A c z)‖^2+57.6)*‖fderiv ℝ (torusMap A c) z (1,0)‖^2) ∧
    (magneticUnit Gyro.epsVac * ‖L • G (torusMap A c z)‖ ≤ 5300 →
      5.7e8*|A z.1 z.2| ≤ ‖fderiv ℝ (torusMap A c) z (1,0)‖)

/-- The local obstruction applies to the same returning torus with its
actual equilibrium and vanishing exterior meridional period. -/
theorem necessary {R z : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space}
    {η t a b β μ P Q H L : ℝ}
    (d : ReturnData R z V G η t a b β)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (eq : L^2*t = μ*(Q-H))
    (nominal : μ*(Q-H) = 28.8) :
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ x ≠ a ∧
    Irrational x ∧ Irrational y ∧
    (∃ γ : ℝ, 0 < γ ∧ x ∈ retained γ 3 ∧ y ∈ retained γ 3) ∧ ∃ A c : ℝ → ℝ → ℝ,
    EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
    closure (core R z) ⊆ core A c ∧
    Disjoint (range (torusMap A c)) (closure (core R z)) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • G) A c x) ∧
    Nonempty (MarkedSeed (torusMap A c) (G ∘ torusMap A c) x β) ∧
    (∀ φ, meridional (torusMap A c) (L • G) φ = L*(2*π*β)) ∧
    Distortion A c G L ∧ AngledStack R z A c V F G L μ P Q H y 0 := by
  obtain ⟨γ,δ,D,C,r,N,m,M,σ,S,pg,bd,pd,center,p,sm,wd,hm,hM,data,side,phys⟩ := d
  obtain ⟨_,_,u,mu,au⟩ := KAMCost.neighbor pg pd hM sm hp ha hb bd
  have sol := separated_match S hp ha hb pg bd pd center p sm wd hm hM data
  obtain ⟨l,pl,go⟩ := Metric.eventually_nhds_iff.mp phys
  filter_upwards [sol,(eventually_lt_nhds pl).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (sub_pos.mpr au)).filter_mono nhdsWithin_le_nhds] with h ok hd hu
  obtain ⟨⟨v,hv,w,hw,plus⟩,⟨j,hj,k,hk,minus⟩⟩ := ok
  have pick : ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ 0 < σ*(x-a) ∧
      ThreeMatched γ δ a b (period S) x y ∧ Setup.Separated (S x).relative y x β := by
    rcases lt_or_gt_of_ne side with neg|pos
    · refine ⟨j,k,?_,?_,mul_pos_of_neg_of_neg neg (sub_neg.mpr hj.2),minus⟩
      all_goals rw [abs_lt]; constructor <;> linarith only [hj.1,hj.2,hk.1,hk.2]
    refine ⟨v,w,?_,?_,mul_pos pos (sub_pos.mpr hv.1),plus⟩
    all_goals rw [abs_lt]; constructor <;> linarith only [hv.1,hv.2,hw.1,hw.2]
  obtain ⟨x,y,dx,dy,sign,e,sep⟩ := pick
  obtain ⟨A,c,emb,⟨seed⟩,nest,apart,tor,met,reg⟩ :=
    go (y := x) (by rw [Real.dist_eq]; exact dx.trans hd) e.mem.1 sign
  have xu : x < u := by linarith only [hu,(abs_lt.mp dx).2]
  have test := (data y e.mem.2 u mu x e.mem.1 xu).prepared
  have aligned : (S x).g = induced ((1:ℝ) • torusMap A c) (G ∘ torusMap A c) := by simpa using met
  have wall : Distortion A c G L := fun z =>
    ⟨similarity emb test aligned one_pos (eq.trans nominal) z,
      distortion emb test aligned one_pos (eq.trans nominal) z⟩
  obtain ⟨tr,gap⟩ := separated_trace (S x) met seed sep
  refine ⟨x,y,dx,dy,fun ex => by simp [ex] at sign,e.irrational₁,e.irrational₂,
    ⟨γ,pg,e.mem.1.1,e.mem.2.1⟩,A,c,emb,seed.ak,nest,apart,tor,⟨seed⟩,marked_meridian seed L,wall,
    angled_stack reg vf vg tf tgi ?_ pm ji tr (S x).pos eq (tr.collar seed.ak emb) gap⟩
  intro q
  obtain ⟨s,ps,val⟩ := seed.vel q
  exact ⟨(L/s) • (x,1),by rw [map_smul,val,smul_smul,div_mul_cancel₀ _ ps.ne']; rfl⟩


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
