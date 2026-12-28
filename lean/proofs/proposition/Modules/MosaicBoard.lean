import Target
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
namespace Mosaic
open Finset
abbrev Cell := Fin 3 → ℤ
variable {p : ℕ} {u : Finset (Finset Cell)}

lemma facts {x : Cell} (hx : ferudunCell p x) :
    x 0 + x 1 + x 2 = 3 * (p:ℤ) ∧ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧
      (x 0 % 3 = 1 ∨ x 0 % 3 = 2) ∧ x 1 % 3 = x 0 % 3 ∧ x 2 % 3 = x 0 % 3 := by
  obtain ⟨e,r,h,hx⟩ := hx
  have := hx 0
  have := hx 1
  have := hx 2
  omega

lemma make (a b c : ℤ) (sum : a+b+c=3*(p:ℤ))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : a%3 = 1 ∨ a%3 = 2) (h1 : b%3 = a%3) (h2 : c%3 = a%3) :
    ferudunCell p ![a,b,c] := by
  refine ⟨sum,a%3,hr,?_⟩
  intro i
  fin_cases i <;> simp <;> omega


def grid (n : ℕ) (q : ℕ × ℕ) : Cell :=
  if q.1+q.2 < n then
    ![3*(q.1:ℤ)+1,3*(q.2:ℤ)+1,3*(n:ℤ)-3*q.1-3*q.2-2]
  else
    ![3*(n:ℤ)-3*q.1-1,3*(n:ℤ)-3*q.2-1,3*(q.1:ℤ)+3*q.2-3*n+2]

def board (n : ℕ) := ((range n) ×ˢ (range n)).image (grid n)

lemma boardCard (n : ℕ) : (board n).card = n^2 := by
  unfold board
  rw [card_image_iff.mpr,card_product,card_range,pow_two]
  intro a _ b _ h
  have e := congrFun h 0
  have f := congrFun h 1
  unfold grid at e f
  split at e <;> split at e <;> simp_all <;> apply Prod.ext <;> omega

lemma mem {n : ℕ} {x : Cell} : x ∈ board n ↔ ferudunCell n x := by
  simp only [board,mem_image,mem_product,mem_range]
  constructor
  · rintro ⟨a,ha,rfl⟩
    unfold grid
    split <;> apply make <;> omega
  intro hx
  have h := facts hx
  rcases h.2.2.2.2.1 with hx'|hx'
  · refine ⟨((x 0 / 3).toNat,(x 1 / 3).toNat),⟨by simp; omega, by simp; omega⟩,?_⟩
    rw [grid, ite_eq_left (by simp; omega)]
    funext i
    fin_cases i <;> simp <;> omega
  · refine ⟨(((3*(n:ℤ)-x 0)/3).toNat,((3*(n:ℤ)-x 1)/3).toNat),
      ⟨by simp; omega, by simp; omega⟩,?_⟩
    rw [grid, ite_eq_right (by simp; omega)]
    funext i
    fin_cases i <;> simp <;> omega

lemma rise {n : ℕ} {x : Cell} (h : x ∈ board n) (h' : x 1 ≠ 1 ∨ x 2 ≠ 1) :
    ∃ y ∈ board n, ferudunAdjacent x y ∧ x 0 < y 0 := by
  have f := facts (mem.mp h)
  by_cases hx : x 0 % 3 = 2
  · refine ⟨![x 0+2,x 1-1,x 2-1], mem.mpr ?_,?_,?_⟩
    · apply make <;> omega
    · simp [ferudunAdjacent]
    · simp
  by_cases hy : x 1 = 1
  · refine ⟨![x 0+1,x 1+1,x 2-2],mem.mpr ?_,?_,?_⟩
    · apply make <;> omega
    · simp [ferudunAdjacent]
    · simp
  refine ⟨![x 0+1,x 1-2,x 2+1],mem.mpr ?_,?_,?_⟩
  · apply make <;> omega
  · simp [ferudunAdjacent]
  · simp

lemma summit {n : ℕ} {s : Finset Cell} (hs : s ⊆ board n) (hne : s.Nonempty)
    (cl : ∀ x ∈ s, ∀ y ∈ board n, ferudunAdjacent x y → y ∈ s) :
    ![3*(n:ℤ)-2,1,1] ∈ s := by
  obtain ⟨x,hx,hm⟩ := exists_max_image s (fun x => x 0) hne
  have eq : x = ![3*(n:ℤ)-2,1,1] := by
    have f := facts (mem.mp (hs hx))
    by_cases hh : x 1 ≠ 1 ∨ x 2 ≠ 1
    · obtain ⟨y,hy,ha,hl⟩ := rise (hs hx) hh
      exact False.elim (hl.not_ge (hm y (cl x hx y hy ha)))
    funext i
    fin_cases i <;> simp <;> omega
  exact eq ▸ hx

lemma flipAdj {x y : Cell} (h : ferudunAdjacent x y) : ferudunAdjacent y x := by
  unfold ferudunAdjacent at *
  rw [sub_sq_comm (y 0), sub_sq_comm (y 1), sub_sq_comm (y 2)]
  exact h

theorem connected {n : ℕ} (hn : 1 ≤ n) : ferudunConnected (board n) := by
  refine ⟨card_pos.mp (by rw [boardCard]; exact pow_pos hn _),?_⟩
  intro s hs hne hne'
  obtain ⟨a,ha,hna⟩ := exists_of_ssubset (show s ⊂ board n from
    ⟨hs,fun h => hne' (Subset.antisymm hs h)⟩)
  by_contra hn'
  push Not at hn'
  have h1 := summit hs hne (fun x hx y hy he => by
    by_contra hny
    exact hn' x hx y hy hny he)
  have h2 := summit (sdiff_subset (s := board n) (t := s))
    ⟨a,mem_sdiff.mpr ⟨ha,hna⟩⟩ (fun x hx y hy he => by
      obtain ⟨hb,hc⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hy, fun h => hn' y h x hb hc (flipAdj he)⟩)
  exact (mem_sdiff.mp h2).2 h1

end Mosaic
