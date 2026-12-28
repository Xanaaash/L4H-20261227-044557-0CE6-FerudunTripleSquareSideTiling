import MosaicTriple
namespace Mosaic
open Finset
abbrev Index := Cell × Fin 3
def keys (k : ℕ) : Finset Index := board k ×ˢ univ
def block (k : ℕ) (q : Index) := (wing k q.2).image (place (3*k) q.1)

variable {k : ℕ} {q r : Index} {x : Cell}

lemma outer (h : x ∈ block k q) : x ∈ piece (3*k) q.1 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  obtain ⟨a,ha,hy⟩ := locate hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact mem_image_of_mem _ (inside (valid q.2 a ha) hz)

lemma oneKey (hq : q ∈ keys k) (hr : r ∈ keys k) (hx : x ∈ block k q)
    (hy : x ∈ block k r) : q = r := by
  have e := unique (mem_product.mp hq).1 (mem_product.mp hr).1 (outer hx) (outer hy)
  refine Prod.ext e ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,h⟩ := mem_image.mp hy
  rw [e] at h
  have e' := placeInj _ _ h
  subst b
  obtain ⟨c,hc,hc'⟩ := locate ha
  obtain ⟨d,hd,hd'⟩ := locate hb
  exact separate q.2 r.2 c hc d hd (unique (valid _ _ hc) (valid _ _ hd) hc' hd')

lemma blockCard (k : ℕ) (q : Index) : (block k q).card = 3*k^2 := by
  rw [block,card_image_of_injective _ (placeInj _ _),wing,
    card_image_of_injective _ (turnInj _),tripleCard]

lemma blockConn (hk : 1 ≤ k) (q : Index) : ferudunConnected (block k q) :=
  liftConn (fun _ _ => placeAdj _ _) (liftConn (turnAdj _) (tripleConn hk))

lemma keyCard (k : ℕ) : (keys k).card = 3*k^2 := by
  simp [keys,boardCard,mul_comm]

theorem assembled (k : ℕ) : (keys k).biUnion (block k) = board (3*k^2) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (outer h)
    rw [show 3*k^2 = k*(3*k) by ring]
    exact inside (mem_product.mp hq).1 ha
  have hp : (keys k : Set Index).PairwiseDisjoint (block k) := by
    intro a ha b hb hn
    exact disjoint_left.mpr (fun _ hx hy => hn (oneKey ha hb hx hy))
  rw [card_biUnion hp,boardCard]
  simp [blockCard,keyCard,pow_two]

def shift (j : Fin 3) : Equiv.Perm (Fin 3) where
  toFun i := i+j
  invFun i := i-j
  left_inv := by intro i; exact (show ∀ a b : Fin 3, a+b-b=a by decide) i j
  right_inv := by intro i; exact (show ∀ a b : Fin 3, a-b+b=a by decide) i j

lemma master (hq : q ∈ keys k) : ferudunCongruent (triple k) (block k q) := by
  let a := q.1
  let d := fun i => (↑(3*k) : ℤ)*((a i-a 0%3)/3)
  have hd (i : Fin 3) : 3*d i = (↑(3*k) : ℤ)*(a i-a 0%3) := by
    have hh : (a i-a 0%3)%3 = 0 := (stripe (mem_product.mp hq).1 i).2
    unfold d
    rw [mul_left_comm,show 3*((a i-a 0%3)/3) = a i-a 0%3 by omega]
  unfold block wing
  rw [image_image]
  by_cases e : a 0 % 3 = 1
  · refine ⟨shift q.2,1,d,Or.inl rfl,?_⟩
    congr 1
    funext x i
    change 1 * x (i+q.2) + 3*d i = place (3*k) a (turn q.2 x) i
    rw [hd]
    simp [place,e,turn,add_comm]
  refine ⟨shift q.2,-1,(fun i => d i + ↑(3*k : ℕ)),Or.inr rfl,?_⟩
  congr 1
  funext x i
  change -1 * x (i+q.2) + 3*(d i + ↑(3*k : ℕ)) = place (3*k) a (turn q.2 x) i
  rw [mul_add,hd]
  simp [place,e,turn]
  ring

end Mosaic
