import MosaicBoard
import Mathlib.Tactic.LinearCombination
namespace Mosaic
open Finset
variable {k m : ℕ} {a b x y : Cell}

def place (k : ℕ) (a x : Cell) : Cell := fun i =>
  (k:ℤ) * (a i - a 0 % 3) + if a 0 % 3 = 1 then x i else 3*(k:ℤ) - x i

def piece (k : ℕ) (a : Cell) := (board k).image (place k a)

lemma bounds (h : x ∈ board k) (i : Fin 3) : 0 < x i ∧ x i < 3*(k:ℤ) := by
  have := facts (mem.mp h)
  fin_cases i <;> simp <;> omega

lemma stripe (h : a ∈ board m) (i : Fin 3) :
    0 ≤ a i - a 0 % 3 ∧ (a i - a 0 % 3) % 3 = 0 := by
  have := facts (mem.mp h)
  fin_cases i <;> simp <;> omega

lemma inside (ha : a ∈ board m) (hx : x ∈ board k) :
    place k a x ∈ board (m*k) := by
  have h := facts (mem.mp ha)
  obtain ⟨hx',r,hr,hr'⟩ := mem.mp hx
  apply mem.mpr
  constructor
  · simp only [place,Nat.cast_mul]
    rcases h.2.2.2.2.1 with e|e
    · simp only [e,ite_true]
      linear_combination (k:ℤ) * h.1 + hx'
    · simp only [e,show (2:ℤ) ≠ 1 by decide,ite_false]
      linear_combination (k:ℤ) * h.1 - hx'
  refine ⟨if a 0 % 3 = 1 then r else 3-r,by split <;> omega,?_⟩
  intro i
  have he := (hr' i).2
  have hf := bounds hx i
  have hg := mul_nonneg (Int.natCast_nonneg k) (stripe ha i).1
  have ht : (↑k * (a i - a 0 % 3) : ℤ) % 3 = 0 := by
    rw [Int.mul_emod,(stripe ha i).2]; simp
  unfold place
  split <;> omega

lemma sameStripe (ha : a ∈ board m) (hb : b ∈ board m)
    (hx : x ∈ board k) (hy : y ∈ board k)
    (eq : place k a x = place k b y) (i : Fin 3) :
    a i - a 0 % 3 ≤ b i - b 0 % 3 := by
  by_contra! he
  have := (stripe ha i).2
  have := (stripe hb i).2
  have h := mul_le_mul_of_nonneg_left
    (show b i - b 0 % 3 + 3 ≤ a i - a 0 % 3 by omega) (Int.natCast_nonneg k)
  rw [mul_add] at h
  have e := congrFun eq i
  have := bounds hx i
  have := bounds hy i
  unfold place at e
  split at e <;> split at e <;> omega

theorem unique (ha : a ∈ board m) (hb : b ∈ board m)
    (hx : x ∈ piece k a) (hy : x ∈ piece k b) : a = b := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hy
  have E := fun i => le_antisymm (sameStripe ha hb hu hv he.symm i)
    (sameStripe hb ha hv hu he i)
  have := E 0
  have := E 1
  have := E 2
  have := (facts (mem.mp ha)).1
  have := (facts (mem.mp hb)).1
  funext i
  have := E i
  omega

lemma placeInj (k : ℕ) (a : Cell) : Function.Injective (place k a) := by
  intro x y he
  funext i
  have h := congrFun he i
  unfold place at h
  split at h <;> omega

lemma placeAdj (k : ℕ) (a : Cell) (h : ferudunAdjacent x y) :
    ferudunAdjacent (place k a x) (place k a y) := by
  unfold ferudunAdjacent at *
  unfold place
  split <;> linear_combination h

lemma liftConn {s : Finset Cell} {f : Cell → Cell}
    (hf : ∀ x y, ferudunAdjacent x y → ferudunAdjacent (f x) (f y))
    (hs : ferudunConnected s) : ferudunConnected (s.image f) := by
  refine ⟨hs.1.image _,?_⟩
  intro t ht hne hnt
  let v := s.filter fun x => f x ∈ t
  have e : v.image f = t := by
    ext z
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hy).2
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (ht h)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h⟩,rfl⟩
  obtain ⟨x,hx,y,hy,hn,ha⟩ := hs.2 v (filter_subset _ _)
    (image_nonempty.mp (e.symm ▸ hne)) (fun h => hnt (by rw [← e,h]))
  exact ⟨f x,(mem_filter.mp hx).2,f y,mem_image_of_mem f hy,
    fun h => hn (mem_filter.mpr ⟨hy,h⟩),hf x y ha⟩

lemma placeCongr (ha : a ∈ board m) (k : ℕ) :
    ferudunCongruent (board k) (piece k a) := by
  let d := fun i => (k:ℤ)*((a i-a 0%3)/3)
  have hd (i : Fin 3) : 3*d i = (k:ℤ)*(a i-a 0%3) := by
    have hh := (stripe ha i).2
    unfold d
    rw [mul_left_comm,show 3*((a i-a 0%3)/3) = a i-a 0%3 by omega]
  by_cases e : a 0 % 3 = 1
  · refine ⟨Equiv.refl _,1,d,Or.inl rfl,?_⟩
    unfold piece
    congr 1
    funext x i
    simp [place,e,hd,add_comm]
  refine ⟨Equiv.refl _,-1,(fun i => d i+k),Or.inr rfl,?_⟩
  unfold piece
  congr 1
  funext x i
  simp [place,e,mul_add,hd]
  ring

lemma siblings {s t v : Finset Cell} (hs : ferudunCongruent v s)
    (ht : ferudunCongruent v t) : ferudunCongruent s t := by
  obtain ⟨σ,e,b,he,rfl⟩ := hs
  obtain ⟨τ,g,c,hg,rfl⟩ := ht
  let u := τ.trans σ.symm
  refine ⟨u,g*e,fun i => c i - g*e*b (u i),?_,?_⟩
  · rcases he with rfl|rfl <;> rcases hg with rfl|rfl <;> norm_num
  rw [image_image]
  congr 1
  funext x i
  simp only [Function.comp_apply,u,Equiv.trans_apply,Equiv.apply_symm_apply]
  rcases he with rfl|rfl <;> ring

lemma pieceCard (k : ℕ) (a : Cell) : (piece k a).card = k^2 := by
  rw [piece,card_image_of_injective _ (placeInj k a),boardCard]

lemma pieceConn (hk : 1 ≤ k) (a : Cell) : ferudunConnected (piece k a) :=
  liftConn (fun _ _ => placeAdj k a) (connected hk)

theorem cover (m k : ℕ) : (board m).biUnion (piece k) = board (m*k) := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨a,ha,hu⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact inside ha hx
  have h : (board m : Set Cell).PairwiseDisjoint (piece k) := by
    intro a ha b hb hn
    exact disjoint_left.mpr (fun _ hx hy => hn (unique ha hb hx hy))
  rw [card_biUnion h,boardCard]
  simp [pieceCard,boardCard,mul_pow]

theorem pieceCount (m : ℕ) (hk : 1 ≤ k) :
    ((board m).image (piece k)).card = m^2 := by
  rw [card_image_iff.mpr,boardCard]
  intro a ha b hb he
  obtain ⟨x,hx⟩ := (pieceConn hk a).1
  exact unique ha hb hx (he ▸ hx)

end Mosaic
