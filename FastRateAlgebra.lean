import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Algebraic kernel of the high-rate six-dictionary-site theorem.
The geometric extension, root-existence/perturbation, measure compactness,
and full theorem are analytical results; this file checks the listed scalar
and finite-index identities and bounds without numerical arithmetic. -/
namespace FiniteDictionaryFast

noncomputable section
open Finset
open scoped BigOperators

def slack (beta Q phi v : ℝ) : ℝ := Q+phi*v-beta*v^2

theorem default_vertical_lift (beta Q l h v : ℝ)
    (hb : 0≤beta) (hl : l≤v) (hh : v≤h) (hQ : 0≤Q+beta*l*h) :
    0≤slack beta Q (beta*(l+h)) v := by
  have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
  have hbp := mul_nonneg hb hp
  unfold slack
  nlinarith only [hQ,hbp]

theorem slack_interpolation (beta Q phi l h t : ℝ)
    (hb : 0≤beta) (ht : 0≤t) (ht1 : t≤1)
    (hl : 0≤slack beta Q phi l) (hh : 0≤slack beta Q phi h) :
    0≤slack beta Q phi ((1-t)*l+t*h) := by
  have he : slack beta Q phi ((1-t)*l+t*h) =
      (1-t)*slack beta Q phi l+t*slack beta Q phi h+
        beta*t*(1-t)*(h-l)^2 := by unfold slack; ring
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hl)
    (mul_nonneg ht hh)) (mul_nonneg (mul_nonneg (mul_nonneg hb ht)
    (sub_nonneg.mpr ht1)) (sq_nonneg _))

theorem affine_between (a0 a1 b0 b1 t : ℝ)
    (ht : 0≤t) (ht1 : t≤1) (h0 : a0≤b0) (h1 : a1≤b1) :
    (1-t)*a0+t*a1≤(1-t)*b0+t*b1 :=
  add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left h1 ht)

theorem tight_endpoint_target (beta qprime s h : ℝ)
    (hs : 0<s) (hd : qprime+beta*s*h≤0) :
    beta*h≤-qprime/s := by
  apply (le_div_iff₀ hs).2
  nlinarith only [hd]

theorem tight_outside_constant (qprime sm sp : ℝ)
    (hq : qprime≤0) (hm : 0<sm) (hs : sm≤sp) :
    -qprime/sp≤-qprime/sm := by
  have hp : 0<sp := lt_of_lt_of_le hm hs
  apply (div_le_div_iff₀ hp hm).2
  exact mul_le_mul_of_nonneg_left hs (neg_nonneg.mpr hq)

theorem tight_outside_slack (alpha beta qprime sm sp M t : ℝ)
    (ha : 0≤alpha) (hb : 0≤beta) (hq : qprime≤0)
    (hm : 0<sm) (hs : sm≤sp) (ht : 0≤t)
    (hM : beta*sp+alpha/sp≤M) :
    0≤slack beta (qprime*t-alpha*t^2) (-qprime/sm+M*t) (sp*t) := by
  have hp : 0<sp := lt_of_lt_of_le hm hs
  have h0 := (div_le_iff₀ hp).mp (tight_outside_constant qprime sm sp hq hm hs)
  have h1 := mul_le_mul_of_nonneg_right hM (le_of_lt hp)
  have h2 : alpha/sp*sp=alpha := div_mul_cancel₀ _ (ne_of_gt hp)
  have hc0 : 0≤qprime+(-qprime/sm)*sp := by linarith only [h0]
  have hc1 : 0≤M*sp-beta*sp^2-alpha := by nlinarith only [h1,h2]
  have he : slack beta (qprime*t-alpha*t^2) (-qprime/sm+M*t) (sp*t) =
      (qprime+(-qprime/sm)*sp)*t+(M*sp-beta*sp^2-alpha)*t^2 := by
    unfold slack; ring
  rw [he]
  exact add_nonneg (mul_nonneg hc0 ht) (mul_nonneg hc1 (sq_nonneg _))

theorem vertical_hinge_jump (delta l h v : ℝ) (hl : l≤v) (hh : v≤h) :
    0≤delta*v-(if 0≤delta then delta*l else delta*h) := by
  split_ifs with hd
  · have h := mul_nonneg hd (sub_nonneg.mpr hl)
    nlinarith only [h]
  · have h := mul_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hd))) (sub_nonneg.mpr hh)
    nlinarith only [h]

theorem rigid_strip_value (a rho d u v s b gamma : ℝ) (hr : rho≠0) :
    a*u^2+(1-a)*v^2+u*(-d+(s*v+gamma)/rho)+rho*v*(-(s*u+b)/rho) =
      a*u^2+(1-a)*v^2-d*u-(s*u+b)*v+u*(s*v+gamma)/rho := by
  field_simp
  ring

theorem leaf_alignment (u v x y rho tau : ℝ)
    (hu : u≠0) (hd : (u-x)*(rho*v)-(v-y)*u=0)
    (ht : tau*u=u-x) : tau*(rho*v)=v-y := by
  have h : (tau*(rho*v)-(v-y))*u=0 := by
    calc
      (tau*(rho*v)-(v-y))*u = (tau*u)*(rho*v)-(v-y)*u := by ring
      _ = 0 := by rw [ht]; exact hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hu)

theorem cramers_group_balance (hu hv lu lv fu fv : ℝ)
    (hd : hu*lv-hv*lu≠0) :
    let pH := (fu*lv-fv*lu)/(hu*lv-hv*lu)
    let pL := (hu*fv-hv*fu)/(hu*lv-hv*lu)
    hu*pH+lu*pL=fu ∧ hv*pH+lv*pL=fv := by
  dsimp
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] <;> apply (div_eq_iff hd).2 <;> ring

theorem typeI_group_vertical (rho k wp wm vp vm hv J : ℝ)
    (hw : wp+wm=1)
    (hs : (rho*k-1)*(wp*vp+wm*vm) = -hv)
    (hJ : J*(vp-vm)=wp*((rho*k-1)*vp+hv)) :
    wp*(vp-hv)+J*(vp-vm)=rho*(k*wp)*vp ∧
      wm*(vm-hv)+J*(vm-vp)=rho*(k*wm)*vm := by
  constructor
  · linear_combination hJ
  · calc
      wm*(vm-hv)+J*(vm-vp) = (wp*vp+wm*vm)-(wp+wm)*hv-(wp*(vp-hv)+J*(vp-vm)) := by ring
      _ = rho*k*(wp*vp+wm*vm)-(wp*(vp-hv)+J*(vp-vm)) := by rw [hw]; nlinarith only [hs]
      _ = rho*(k*wm)*vm := by linear_combination -hJ

-- Finite graph: work with the mass-weighted generator, so that the
-- proof also tolerates zero-mass relay vertices satisfying force balance.
variable {ι : Type*} [Fintype ι]

def flux (J : ι→ι→ℝ) (f : ι→ℝ) (i : ι) : ℝ := ∑ j, J i j*(f j-f i)

theorem flux_work (J : ι→ι→ℝ) (f g : ι→ℝ)
    (hs : ∀ i j, J i j=J j i) :
    ∑ i, f i*flux J g i = ∑ i, g i*flux J f i := by
  simp only [flux, Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j i]
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem flux_sum_zero (J : ι→ι→ℝ) (f : ι→ℝ)
    (hs : ∀ i j, J i j=J j i) : ∑ i, flux J f i=0 := by
  have h := flux_work J (fun _ => 1) f hs
  simpa [flux] using h

def hinge (t x : ℝ) : ℝ := max (x-t) 0

theorem hinge_subgrad (t x y : ℝ) :
    (if t<x then y-x else 0)≤hinge t y-hinge t x := by
  unfold hinge
  split_ifs with hx
  · rw [max_eq_left (by linarith : 0≤x-t)]
    have hh : y-t≤max (y-t) 0 := le_max_left _ _
    linarith
  · rw [max_eq_right (by linarith : x-t≤0)]
    have hh : 0≤max (y-t) 0 := le_max_right _ _
    linarith

theorem hinge_flux_lower (J : ι→ι→ℝ) (p u : ι→ℝ) (U t : ℝ)
    (hp : ∀ i, 0≤p i) (hU : 0≤U) (hu : ∀ i, |u i|≤U)
    (hJ : ∀ i j, 0≤J i j) (hforce : ∀ i, flux J u i=-(p i)*u i) (i : ι) :
    -(p i)*U≤flux J (fun k => hinge t (u k)) i := by
  by_cases hx : t<u i
  · have hh : flux J u i≤flux J (fun k => hinge t (u k)) i := by
      unfold flux
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hJ i j)
      simpa [hx] using hinge_subgrad t (u i) (u j)
    rw [hforce] at hh
    have h := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hu i)) (hp i)
    linarith only [hh,h]
  · have hh : 0≤flux J (fun k => hinge t (u k)) i := by
      unfold flux
      apply Finset.sum_nonneg
      intro j hj
      apply mul_nonneg (hJ i j)
      simpa [hx] using hinge_subgrad t (u i) (u j)
    exact le_trans (by nlinarith only [mul_nonneg (hp i) hU]) hh

theorem hinge_correlation_bound (J : ι→ι→ℝ) (p u v : ι→ℝ) (U V rho t : ℝ)
    (hp : ∀ i, 0≤p i) (hsum : ∑ i, p i=1)
    (hU : 0≤U) (hV : 0≤V) (hu : ∀ i, |u i|≤U) (hv : ∀ i, |v i|≤V)
    (hr : 0<rho) (hJ : ∀ i j, 0≤J i j) (hs : ∀ i j, J i j=J j i)
    (hf : ∀ i, flux J u i=-(p i)*u i)
    (hg : ∀ i, flux J v i= -rho*p i*v i) :
    rho*|∑ i, p i*v i*hinge t (u i)|≤2*U*V := by
  let f : ι→ℝ := fun i => hinge t (u i)
  have hl : ∀ i, -(p i)*U≤flux J f i := hinge_flux_lower J p u U t hp hU hu hJ hf
  have hzero := flux_sum_zero J f hs
  have ha : ∑ i, |flux J f i|≤2*U := by
    calc
      ∑ i, |flux J f i| ≤ ∑ i, (flux J f i+2*U*p i) := by
        apply Finset.sum_le_sum
        intro i hi
        apply abs_le.mpr
        constructor
        · linarith only [hl i]
        · have hh := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hU) (hp i)
          linarith only [hh]
      _ = 2*U := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hzero,hsum]; ring
  have hw := flux_work J v f hs
  have hsumid : (∑ i, v i*flux J f i)= -rho*(∑ i, p i*v i*f i) := by
    rw [hw,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hg]
    ring
  calc
    rho*|∑ i, p i*v i*hinge t (u i)| = |∑ i, v i*flux J f i| := by
      rw [hsumid, abs_mul, abs_neg, abs_of_pos hr]
    _ ≤ ∑ i, |v i*flux J f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, V*|flux J f i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)
    _ = V*(∑ i, |flux J f i|) := by rw [Finset.mul_sum]
    _ ≤ 2*U*V := by nlinarith only [mul_le_mul_of_nonneg_left ha hV]

-- A precise count for the three-section union; coincident nodes can only
-- decrease the cardinality. Padding with empty sections is allowed.
theorem six_site_union {α : Type*} [DecidableEq α] (a b c : Finset α)
    (ha : a.card≤2) (hb : b.card≤2) (hc : c.card≤2) : ((a∪b)∪c).card≤6 := by
  have h1 := Finset.card_union_le a b
  have h2 := Finset.card_union_le (a∪b) c
  omega

#print axioms default_vertical_lift
#print axioms slack_interpolation
#print axioms tight_outside_slack
#print axioms vertical_hinge_jump
#print axioms leaf_alignment
#print axioms cramers_group_balance
#print axioms typeI_group_vertical
#print axioms hinge_correlation_bound
#print axioms six_site_union
end
end FiniteDictionaryFast
