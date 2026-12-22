module
import all C13CliqueSevenBipartiteCore

/-! Christian Hissibini, private. The complete cut components cannot
send marked edges out or induce edges among their active vertices. -/
namespace Erdos556External.C13CliqueSevenCoreContacts

open RamseyC12 C13PathsOnDisjointSets C13CliqueSevenBipartiteCore C13CliqueTenRowLedger
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {H L H₀ L₀ : Finset (Fin n)} {start : Fin n}

def FreeFive {n : Nat} (G : Graph n) (H L : Finset (Fin n)) : Prop :=
  ∀ x∈H,∀ y∈H,¬Nonempty (On (relation G) 5 x y (↑(H∪L) : Set (Fin n)))

private theorem five (free : FreeFive G H L) (a b c d e f : Fin n)
    (start : a∈H) (finish : f∈H) (once : [a,b,c,d,e,f].Nodup)
    (all : ∀ z∈[a,b,c,d,e,f],z∈H∪L)
    (ab : G.adj a b=true) (bc : G.adj b c=true) (cd : G.adj c d=true)
    (de : G.adj d e=true) (ef : G.adj e f=true) : False := by
  let word : Fin 6→Fin n := ![a,b,c,d,e,f]
  have distinct : Function.Injective word := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at once
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [word] at h ⊢ <;> omega
  let P : (relation G).SimplePath 5 a f := ⟨word,distinct,rfl,rfl,by
    intro i
    fin_cases i <;> assumption⟩
  exact free a start f finish ⟨⟨P,fun i=>all (word i) (by fin_cases i <;> simp [word])⟩⟩

private theorem link (Q : CompleteComponent G H₀ L₀ start) {a b : Fin n}
    (inA : a∈Q.left) (inB : b∈Q.right) : G.adj a b=true := by
  have h : b∈row G L₀ a := (Q.left_rows a inA).symm ▸ inB
  exact (Finset.mem_filter.mp h).2

private theorem three_from {D : Finset (Fin n)} {a : Fin n} (ha : a∈D) (three : 3≤D.card) :
    ∃ b∈D,∃ c∈D,a≠b ∧ a≠c ∧ b≠c := by
  classical
  obtain ⟨b,hb,ba⟩ := Finset.exists_mem_notMem_of_card_lt_card (show ({a} : Finset (Fin n)).card < D.card by simp;omega)
  obtain ⟨c,hc,other⟩ := Finset.exists_mem_notMem_of_card_lt_card (show ({a,b} : Finset (Fin n)).card < D.card by
    have cap := Finset.card_insert_le a ({b} : Finset (Fin n))
    rw [Finset.card_singleton] at cap
    omega)
  exact ⟨b,hb,c,hc,(by simpa using ba : b≠a).symm,fun eq=>other (by simp [eq]),fun eq=>other (by simp [eq])⟩

theorem no_marked_contact (Q : CompleteComponent G H₀ L₀ start) (apart : Disjoint H L)
    (inclH : H₀⊆H) (inclL : L₀⊆L) (free : FreeFive G H L)
    {a w : Fin n} (aD : a∈Q.left) (wH : w∈H) (away : w∉Q.left) :
    G.adj a w≠true := by
  classical
  intro aw
  obtain ⟨b,bD,c,cD,ab,ac,bc⟩ := three_from aD (by rw [Q.left_size])
  obtain ⟨x,xD⟩ := Finset.card_pos.mp (show 0<Q.right.card by have := Q.right_size;omega)
  obtain ⟨y,yD,yx⟩ := Finset.exists_mem_ne (show 1<Q.right.card by have := Q.right_size;omega) x
  have aH := inclH (Q.left_sub aD)
  have bH := inclH (Q.left_sub bD)
  have cH := inclH (Q.left_sub cD)
  have xL := inclL (Q.right_sub xD)
  have yL := inclL (Q.right_sub yD)
  have cross {u v : Fin n} (h : u∈H) (l : v∈L) : u≠v := fun eq=>Finset.disjoint_left.mp apart h (eq.symm ▸ l)
  have wa : w≠a := fun eq=>away (eq.symm ▸ aD)
  have wb : w≠b := fun eq=>away (eq.symm ▸ bD)
  have wc : w≠c := fun eq=>away (eq.symm ▸ cD)
  have once : [w,a,x,b,y,c].Nodup := by
    simp [List.nodup_cons,wa,wb,wc,cross wH xL,cross wH yL,cross aH xL,cross aH yL,
      ab,ac,(cross bH xL).symm,(cross cH xL).symm,yx.symm,cross bH yL,bc,(cross cH yL).symm]
  refine five free w a x b y c wH cH once ?_ ((G.symm _ _).trans aw)
    (link Q aD xD) ((G.symm _ _).trans (link Q bD xD)) (link Q bD yD) ((G.symm _ _).trans (link Q cD yD))
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [*]

theorem stable_within (Q : CompleteComponent G H₀ L₀ start) (apart : Disjoint H L)
    (inclH : H₀⊆H) (inclL : L₀⊆L) (free : FreeFive G H L)
    {x y : Fin n} (xD : x∈Q.right) (yD : y∈Q.right) : G.adj x y≠true := by
  classical
  intro edge
  have xy : x≠y := by rintro rfl;simp [G.loopless] at edge
  have room : ({x,y} : Finset (Fin n)).card < Q.right.card := by
    have size := Finset.card_insert_le x ({y} : Finset (Fin n))
    have min := Q.right_size
    rw [Finset.card_singleton] at size
    omega
  obtain ⟨z,zD,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  have xz : x≠z := fun eq=>fresh (by simp [eq.symm])
  have yz : y≠z := fun eq=>fresh (by simp [eq.symm])
  obtain ⟨b,bD,c,cD,ab,ac,bc⟩ := three_from Q.anchor (by rw [Q.left_size])
  have aH := inclH (Q.left_sub Q.anchor)
  have bH := inclH (Q.left_sub bD)
  have cH := inclH (Q.left_sub cD)
  have xL := inclL (Q.right_sub xD)
  have yL := inclL (Q.right_sub yD)
  have zL := inclL (Q.right_sub zD)
  have cross {u v : Fin n} (h : u∈H) (l : v∈L) : u≠v := fun eq=>Finset.disjoint_left.mp apart h (eq.symm ▸ l)
  have once : [start,x,y,b,z,c].Nodup := by
    simp [List.nodup_cons,ab,ac,bc,xy,xz,yz,cross aH xL,cross aH yL,cross aH zL,
      (cross bH xL).symm,(cross bH yL).symm,cross bH zL,(cross cH xL).symm,
      (cross cH yL).symm,(cross cH zL).symm]
  refine five free start x y b z c aH cH once ?_ (link Q Q.anchor xD) edge
    ((G.symm _ _).trans (link Q bD yD)) (link Q bD zD) ((G.symm _ _).trans (link Q cD zD))
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [*]

theorem stable_across (Q : CompleteComponent G H₀ L₀ start) (apart : Disjoint H L)
    (inclH : H₀⊆H) (inclL : L₀⊆L) (free : FreeFive G H L)
    {x y u : Fin n} (xD : x∈Q.right) (yL : y∈L) (yOff : y∉Q.right)
    (uH : u∈H) (uOff : u∉Q.left) (yu : G.adj y u=true) :
    G.adj x y≠true := by
  classical
  intro edge
  obtain ⟨b,bD,c,cD,ab,ac,bc⟩ := three_from Q.anchor (by rw [Q.left_size])
  obtain ⟨z,zD,zx⟩ := Finset.exists_mem_ne (show 1<Q.right.card by have := Q.right_size;omega) x
  have aH := inclH (Q.left_sub Q.anchor)
  have bH := inclH (Q.left_sub bD)
  have xL := inclL (Q.right_sub xD)
  have zL := inclL (Q.right_sub zD)
  have cross {u v : Fin n} (h : u∈H) (l : v∈L) : u≠v := fun eq=>Finset.disjoint_left.mp apart h (eq.symm ▸ l)
  have ay := cross aH yL
  have xy : x≠y := fun eq=>yOff (eq ▸ xD)
  have zy : z≠y := fun eq=>yOff (eq ▸ zD)
  have au : start≠u := fun eq=>uOff (eq ▸ Q.anchor)
  have bu : b≠u := fun eq=>uOff (eq ▸ bD)
  have once : [start,z,b,x,y,u].Nodup := by
    simp [List.nodup_cons,ab,ay,xy,zy,au,bu,zx,cross aH zL,cross aH xL,(cross bH zL).symm,
      cross bH xL,cross bH yL,(cross uH zL).symm,(cross uH xL).symm,(cross uH yL).symm]
  refine five free start z b x y u aH uH once ?_ (link Q Q.anchor zD)
    ((G.symm _ _).trans (link Q bD zD)) (link Q bD xD) edge yu
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [*]

#print axioms no_marked_contact
#print axioms stable_within
#print axioms stable_across
end Erdos556External.C13CliqueSevenCoreContacts
