/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOffset

/-! # Constructing both real graphs and their canonical periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData




structure GaugeSurface (m M : ℝ) where
  H : Ham
  V : Ham
  U : Domain H V m M

namespace GaugeSurface
variable {m M : ℝ} (S : GaugeSurface m M)

def AnalyticPeriod (f b : ℝ) :=
  ∃ g : TiltGraph S.H S.V (1/2) 2 f b, (∀ z, (z,g.mom z) ∈ S.U.S) ∧
    AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ

open scoped Classical in
def period (f : ℝ) : ℝ :=
  if h : ∃ b, S.U.HasPeriod f b then h.choose else 0

theorem period_eq {f b : ℝ} (pm : 0 < m) (pM : 0 < M) (h : S.U.HasPeriod f b) :
    S.period f = b := by
  have ex : ∃ c, S.U.HasPeriod f c := ⟨b,h⟩
  rw [period,dite_eq_left ex]
  exact S.U.unique_period pm pM ex.choose_spec h

theorem of_analytic {f b : ℝ} (h : S.AnalyticPeriod f b) : S.U.HasPeriod f b := by
  obtain ⟨g,u,_⟩ := h
  exact ⟨g,u⟩

end GaugeSurface

variable {m M : ℝ}

def SurfacePair (D C r R freq x y : ℝ) (L T : GaugeSurface m M) :=
  ∃ (q : Plan) (A B J Q : ℝ) (g : GaugePair q x y D A B J Q) (w : Allowed q freq),
    0 < Q ∧ r ≤ 1/Q ∧ 1/Q ≤ R ∧ 81*A*D^2 ≤ q.e ∧ 81*B*D^2+6*D ≤ q.e ∧
    q.run.budget.tailFactor*q.e^2 +
      Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * D^2 ≤ C*D^2 ∧
    g.setup.Tube freq ∧ g.setup.Compatible 1 L.U ∧ g.setup.Compatible (1+(x-y)/D) T.U


theorem SurfacePair.realize {D C r R f x y : ℝ} {L T : GaugeSurface m M}
    (h : SurfacePair D C r R f x y L T) (pm : 0 < m) (pM : 0 < M)
    (width : x-y ≤ D) (close : |y-f| ≤ D) :
    L.AnalyticPeriod f (L.period f) ∧ T.AnalyticPeriod f (T.period f) ∧
      PairInput D C r R f x y (L.period f) (T.period f) := by
  obtain ⟨q,A,B,J,Q,g,w,pq,lo,hi,he,hv,cost,tube,l,t⟩ := h
  obtain ⟨G,i,s,up⟩ := Setup.iterate ((g.bounds close).initial he hv) (tube.prepared w)
  have h : g.setup.Sequence w G := ⟨i,s,up⟩
  obtain ⟨F,_,_,graph⟩ := h.period_graph (b := 0) (fun _ _ => rfl)
  have get (S : GaugeSurface m M) (z : ℝ) (hz : 1 ≤ z) (le : z ≤ 2)
      (c : g.setup.Compatible z S.U) :
      S.AnalyticPeriod f (S.period f) ∧ g.setup.SliceAt f z (S.period f) := by
    have mem : (z:ℂ) ∈ ball (0:ℂ) q.ρ := by
      rw [g.radius,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < z)]
      linarith
    have e : slice (g.setup.seed z).X = Prod.fst := by
      funext a
      exact Complex.ofReal_re a.1
    have an : S.AnalyticPeriod f (F z).re := graph e mem c
    have pr := S.of_analytic an
    rw [S.period_eq pm pM pr]
    exact ⟨an,mem,e,S.H,S.V,m,M,S.U,pm,pM,c,pr⟩
  obtain ⟨al,sl⟩ := get L 1 le_rfl (by norm_num) l
  have pd := g.pd
  obtain ⟨at',st⟩ := get T _ (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr g.lt.le) pd.le))
    (by linarith [(div_le_one pd).mpr width]) t
  exact ⟨al,at',g.input w pq lo hi close he hv cost tube sl st⟩

end PlasmaLean.Circular.CoilControl.Newton
