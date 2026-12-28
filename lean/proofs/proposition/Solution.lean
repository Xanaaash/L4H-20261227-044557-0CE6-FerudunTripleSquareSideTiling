import Target
import MosaicAssembly
open Mosaic Finset

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  refine ⟨(keys k).image (block k),?_,?_,?_,?_,?_⟩
  · rw [card_image_iff.mpr,keyCard]
    intro a ha b hb he
    obtain ⟨x,hx⟩ := (blockConn hk a).1
    exact oneKey ha hb hx (he ▸ hx)
  · intro s hs
    obtain ⟨a,_,rfl⟩ := mem_image.mp hs
    exact ⟨blockCard k a,blockConn hk a⟩
  · intro s hs t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    exact siblings (master ha) (master hb)
  · intro x
    rw [← mem,← assembled,mem_biUnion]
    simp
  intro s hs t ht x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  exact congrArg (block k) (oneKey ha hb hx hy)
