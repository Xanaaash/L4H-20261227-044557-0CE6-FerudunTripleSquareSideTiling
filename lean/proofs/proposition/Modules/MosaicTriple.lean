import MosaicSplit
namespace Mosaic
open Finset

lemma closedPart {s t : Finset Cell} (hs : ferudunConnected s)
    (hc : ∀ x ∈ t, ∀ y ∈ s, ferudunAdjacent x y → y ∈ t)
    {a : Cell} (ha : a ∈ s) (hb : a ∈ t) : s ⊆ t := by
  by_cases e : s ∩ t = s
  · exact fun _ h => (mem_inter.mp (show _ ∈ s ∩ t from e.symm ▸ h)).2
  obtain ⟨x,hx,y,hy,hn,he⟩ := hs.2 (s ∩ t) inter_subset_left
    ⟨a,mem_inter.mpr ⟨ha,hb⟩⟩ e
  exact False.elim (hn (mem_inter.mpr ⟨hy,hc x (mem_inter.mp hx).2 y hy he⟩))

lemma joinConn {s v : Finset Cell} (hs : ferudunConnected s)
    (hv : ferudunConnected v) {a b : Cell} (ha : a ∈ s) (hb : b ∈ v)
    (he : ferudunAdjacent a b) : ferudunConnected (s ∪ v) := by
  refine ⟨⟨a,mem_union_left _ ha⟩,?_⟩
  intro t ht hne hn
  by_contra neg
  push Not at neg
  have cl : ∀ x ∈ t, ∀ y ∈ s ∪ v, ferudunAdjacent x y → y ∈ t := by
    intro x hx y hy h
    by_contra h'
    exact neg x hx y hy h' h
  have cs (w : Cell) := closedPart (a:=w) (t:=t) hs (fun x hx y hy => cl x hx y (mem_union_left _ hy))
  have cv (w : Cell) := closedPart (a:=w) (t:=t) hv (fun x hx y hy => cl x hx y (mem_union_right _ hy))
  obtain ⟨z,hz⟩ := hne
  have hta : a ∈ t := by
    rcases mem_union.mp (ht hz) with h|h
    · exact cs z h hz ha
    exact cl b (cv z h hz hb) a (mem_union_left _ ha) (flipAdj he)
  exact hn (Subset.antisymm ht (union_subset (cs a ha hta)
    (cv b hb (cl a hta b (mem_union_right _ hb) he))))

def corner : Cell := ![7,1,1]
def middle : Cell := ![5,2,2]
def edge : Cell := ![4,4,1]

def triple (k : ℕ) := piece k corner ∪ piece k middle ∪ piece k edge

theorem tripleConn {k : ℕ} (hk : 1 ≤ k) : ferudunConnected (triple k) := by
  let x : Cell := ![1,1,3*(k:ℤ)-2]
  let y : Cell := ![1,3*(k:ℤ)-2,1]
  let z : Cell := ![3*(k:ℤ)-2,1,1]
  have hx : x ∈ board k := mem.mpr (by unfold x; apply make <;> omega)
  have hy : y ∈ board k := mem.mpr (by unfold y; apply make <;> omega)
  have hz : z ∈ board k := mem.mpr (by unfold z; apply make <;> omega)
  have h := joinConn (pieceConn hk corner) (pieceConn hk middle)
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (by
      norm_num [ferudunAdjacent,place,corner,middle,x,y]
      ring)
  exact joinConn h (pieceConn hk edge)
    (mem_union_right _ (mem_image_of_mem _ hx)) (mem_image_of_mem _ hz) (by
      norm_num [ferudunAdjacent,place,middle,edge,x,z]
      ring)

def basis : Finset Cell := {corner,middle,edge}
def turn (j : Fin 3) (x : Cell) : Cell := fun i => x (i+j)

lemma separate : ∀ i j : Fin 3, ∀ a ∈ basis, ∀ b ∈ basis,
    turn i a = turn j b → i = j := by
  decide

lemma valid : ∀ i : Fin 3, ∀ a ∈ basis, turn i a ∈ board 3 := by
  decide

lemma turnInj (j : Fin 3) : Function.Injective (turn j) := by
  intro x y h
  funext i
  have e : ∀ a b : Fin 3, a-b+b=a := by decide
  simpa only [turn,e i j] using congrFun h (i-j)

lemma turnAdj (j : Fin 3) (x y : Cell) (h : ferudunAdjacent x y) :
    ferudunAdjacent (turn j x) (turn j y) := by
  unfold ferudunAdjacent at *
  fin_cases j <;> norm_num [turn] <;> linear_combination h

lemma turnInside {k : ℕ} {x : Cell} (hx : x ∈ board k) (j : Fin 3) :
    turn j x ∈ board k := by
  obtain ⟨e,r,hr,hy⟩ := mem.mp hx
  refine mem.mpr ⟨?_,r,hr,fun i => hy (i+j)⟩
  fin_cases j <;> norm_num [turn] <;> omega

lemma permute (k : ℕ) (j : Fin 3) (a : Cell) (ha : a ∈ basis) (x : Cell) :
    turn j (place k a x) = place k (turn j a) (turn j x) := by
  have e : ∀ l : Fin 3, ∀ b ∈ basis, b (0+l) % 3 = b 0 % 3 := by decide
  funext i
  simp only [turn,place,e j a ha]

lemma tripleCard (k : ℕ) : (triple k).card = 3*k^2 := by
  have aux : ∀ a ∈ basis, ∀ b ∈ basis, a ≠ b → Disjoint (piece k a) (piece k b) := by
    intro a ha b hb hn
    have all : ∀ c ∈ basis, c ∈ board 3 := by decide
    have va := all a ha
    have vb := all b hb
    exact disjoint_left.mpr fun _ hx hy => hn (unique va vb hx hy)
  rw [triple,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨aux corner (by decide) edge (by decide) (by decide),
     aux middle (by decide) edge (by decide) (by decide)⟩),
    card_union_of_disjoint (aux corner (by decide) middle (by decide) (by decide))]
  simp only [pieceCard]
  omega

def wing (k : ℕ) (j : Fin 3) := (triple k).image (turn j)

theorem locate {k : ℕ} {j : Fin 3} {x : Cell} (hx : x ∈ wing k j) :
    ∃ a ∈ basis, x ∈ piece k (turn j a) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have hp : ∃ a ∈ basis, y ∈ piece k a := by
    rcases mem_union.mp hy with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨corner,by decide,h⟩
      exact ⟨middle,by decide,h⟩
    exact ⟨edge,by decide,h⟩
  obtain ⟨a,ha,h⟩ := hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact ⟨a,ha,mem_image.mpr ⟨turn j u,turnInside hu j,(permute k j a ha u).symm⟩⟩

end Mosaic
