module
import all C24StockLocal

namespace Erdos556External.C24StockMatching
open SimpleGraph Erdos556.OddWindows TwoPathExtension
open C24StockLocal (pt)
open ShortExteriorSplice (ExtendsBy)
open scoped Classical
set_option autoImplicit false
universe u

private theorem of_walk {V : Type u} {p i : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (roof : i+3 ≤ p) {x y : Outside P} (W : (GraphPathComponents.outsideGraph G P).Walk x y)
    (once : W.IsPath) (lower : 2 ≤ W.length) (upper : W.length ≤ 9)
    (enter : G.Adj (pt P i (by omega)) x.val) (leave : G.Adj y.val (pt P (i+3) roof)) :
    ExtendsBy P 8 :=
  ShortExteriorSplice.insert_between G P ⟨i,by omega⟩ ⟨i+3,by omega⟩
    (by change i < i+3;omega) W (by change i+3 < i+(W.length+2);omega)
    (by change i+(W.length+2) ≤ i+3+8;omega) once enter leave

private theorem neighbor_other {V : Type u} [DecidableEq V] (X : Finset V) {x : V}
    (large : 2 ≤ X.card) (hx : x∈X) : ∃ y∈X,y≠x := by
  have count := Finset.card_erase_add_one hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (X.erase x).card by omega)
  exact ⟨y,Finset.mem_of_mem_erase hy,(Finset.mem_erase.mp hy).1⟩

private theorem walk_of_three {V : Type u} (H : SimpleGraph V) {a b c : V}
    (ab : H.Adj a b) (bc : H.Adj b c) (ac : a≠c) :
    (Walk.cons ab (Walk.cons bc Walk.nil)).IsPath := by
  rw [Walk.isPath_def]
  simp [Walk.support_cons, ab.ne, bc.ne, ac]

private theorem walk_of_four {V : Type u} (H : SimpleGraph V) {a b c d : V}
    (ab : H.Adj a b) (bc : H.Adj b c) (cd : H.Adj c d)
    (ac : a≠c) (ad : a≠d) (bd : b≠d) :
    (Walk.cons ab (Walk.cons bc (Walk.cons cd Walk.nil))).IsPath := by
  rw [Walk.isPath_def]
  simp [Walk.support_cons, ab.ne, bc.ne, cd.ne, ac, ad, bd]

theorem small_union {V : Type u} [Fintype V] {p i : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (roof : i+3 ≤ p) (absent : ¬ExtendsBy P 8)
    (X Y : Finset (Outside P)) (left : 2 ≤ X.card) (right : 2 ≤ Y.card)
    (enter : ∀ x∈X,G.Adj (pt P i (by omega)) x.val)
    (leave : ∀ y∈Y,G.Adj y.val (pt P (i+3) roof))
    (linked : ∀ x∈X,∀ y∈Y,x≠y → G.Adj x.val y.val) :
    X=Y ∧ X.card=2 := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  by_cases meet : ∃ w,w∈X ∧ w∈Y
  · obtain ⟨w,wx,wy⟩ := meet
    have same {u v : Outside P} (ux : u∈X) (vy : v∈Y) (uw : u≠w) (vw : v≠w) : u=v := by
      by_contra uv
      let step1 : H.Adj u v := linked u ux v vy uv
      let step2 : H.Adj v w := (linked w wx v vy vw.symm).symm
      exact absent (of_walk G P roof (Walk.cons step1 (Walk.cons step2 Walk.nil))
        (walk_of_three H step1 step2 uw) (by simp) (by simp) (enter u ux) (leave w wy))
    obtain ⟨a,ax,aw⟩ := neighbor_other X left wx
    obtain ⟨b,byB,bw⟩ := neighbor_other Y right wy
    have eq := same ax byB aw bw
    subst b
    have xPair : X=({w,a} : Finset (Outside P)) := by
      ext z
      constructor
      · intro zx
        by_cases zw : z=w
        · simp [zw]
        have za := same zx byB zw aw
        simp [za]
      intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> assumption
    have yPair : Y=({w,a} : Finset (Outside P)) := by
      ext z
      constructor
      · intro zy
        by_cases zw : z=w
        · simp [zw]
        have az := same ax zy aw zw
        simp [←az]
      intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> assumption
    exact ⟨xPair.trans yPair.symm,by rw [xPair]; simp [aw.symm]⟩
  have separate {x y : Outside P} (hx : x∈X) (hy : y∈Y) : x≠y :=
    fun eq=>meet ⟨x,hx,eq ▸ hy⟩
  obtain ⟨a,ax⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  obtain ⟨b,bx,ba⟩ := neighbor_other X left ax
  obtain ⟨c,cy⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨d,dy,dc⟩ := neighbor_other Y right cy
  let step1 : H.Adj a c := linked a ax c cy (separate ax cy)
  let step2 : H.Adj c b := (linked b bx c cy (separate bx cy)).symm
  let step3 : H.Adj b d := linked b bx d dy (separate bx dy)
  exact (absent (of_walk G P roof (Walk.cons step1 (Walk.cons step2 (Walk.cons step3 Walk.nil)))
    (walk_of_four H step1 step2 step3 ba.symm (separate ax dy) dc.symm)
    (by simp) (by simp) (enter a ax) (leave d dy))).elim

#print axioms small_union
end Erdos556External.C24StockMatching
