module
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Christian Hissibini, private. Small reflected family of paths in the
six-by-seven kernel. Only triples of missing cross-edges are covered. -/
namespace Erdos556External.C13F0Paths

open SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 8192

def code (u v : Fin 13) : Nat := 7*min u.val v.val+(max u.val v.val-6)

def cross (u v : Fin 13) : Prop := (u.val<6 ∧ 6≤v.val) ∨ (v.val<6 ∧ 6≤u.val)

def cut (missing : Finset (Fin 42)) : SimpleGraph (Fin 13) where
  Adj u v := cross u v ∧ ∀ e∈missing,code u v≠e.val
  symm := ⟨by
    intro u v edge
    exact ⟨edge.1.symm,by simpa [code,min_comm,max_comm] using edge.2⟩⟩
  loopless := ⟨by intro u edge;rcases edge.1 with h|h <;> omega⟩

private abbrev Candidate := List (Fin 13) × Nat

private def aPath : List Candidate := [
  ([0, 6, 2, 8, 3, 12, 5, 7, 4, 9, 1], 2270569776129),
  ([0, 7, 2, 9, 3, 11, 5, 6, 4, 10, 1], 1138518820866),
  ([0, 12, 2, 11, 4, 7, 3, 10, 5, 8, 1], 696360895040),
  ([0, 10, 2, 6, 3, 9, 5, 11, 4, 12, 1], 1400178499600),
  ([0, 11, 3, 6, 4, 8, 2, 10, 5, 12, 1], 2750190788640),
  ([0, 10, 2, 12, 4, 8, 3, 7, 5, 9, 1], 361864889360),
  ([0, 6, 5, 8, 3, 12, 4, 11, 2, 7, 1], 197711659265),
  ([0, 6, 3, 12, 5, 11, 2, 8, 4, 10, 1], 3304040499201),
  ([0, 6, 2, 11, 4, 9, 3, 7, 5, 12, 1], 2278501670913)]

private def crossPath : List Candidate := [
  ([0, 7, 1, 8, 4, 10, 5, 11, 3, 9, 2, 6], 1654720185090),
  ([0, 8, 5, 7, 2, 10, 1, 11, 4, 12, 3, 6], 232064849924),
  ([0, 12, 2, 8, 1, 10, 3, 7, 4, 9, 5, 6], 311960865344),
  ([0, 11, 2, 7, 4, 9, 3, 8, 5, 12, 1, 6], 2339172294816),
  ([0, 9, 1, 12, 2, 11, 3, 7, 5, 10, 4, 6], 623111578632),
  ([0, 10, 2, 9, 1, 7, 4, 11, 5, 12, 3, 6], 3307798398224),
  ([0, 10, 3, 8, 4, 12, 2, 11, 1, 9, 5, 6], 327534777360),
  ([0, 12, 1, 9, 5, 7, 3, 11, 4, 8, 2, 6], 353332454464),
  ([0, 7, 1, 12, 5, 11, 4, 10, 3, 8, 2, 6], 3311461818626),
  ([0, 7, 1, 10, 4, 12, 5, 11, 3, 8, 2, 6], 3320085301506)]

private def bPath : List Candidate := [
  ([6, 0, 8, 1, 9, 3, 10, 5, 11, 2, 12, 4, 7], 1667036087813),
  ([6, 1, 10, 2, 12, 5, 9, 4, 8, 3, 11, 0, 7], 2477199198370),
  ([6, 3, 10, 0, 12, 1, 11, 4, 8, 2, 9, 5, 7], 353296920656),
  ([6, 2, 8, 5, 11, 0, 9, 1, 10, 4, 12, 3, 7], 1258563914792),
  ([6, 4, 9, 0, 12, 1, 8, 3, 11, 2, 10, 5, 7], 620967502408),
  ([6, 0, 9, 3, 12, 5, 8, 2, 10, 4, 11, 1, 7], 2349498437897),
  ([6, 5, 12, 1, 10, 0, 8, 4, 11, 2, 9, 3, 7], 2243068307476),
  ([6, 5, 12, 4, 10, 0, 8, 3, 11, 1, 9, 2, 7], 2254933496852),
  ([6, 1, 10, 5, 8, 3, 12, 2, 9, 4, 11, 0, 7], 698075973794),
  ([6, 2, 11, 0, 8, 1, 10, 3, 12, 5, 9, 4, 7], 2476753832484),
  ([6, 4, 10, 2, 12, 0, 11, 3, 9, 5, 8, 1, 7], 416965460832),
  ([6, 0, 10, 2, 8, 4, 11, 5, 9, 1, 12, 3, 7], 1384191960081)]

private def avoidLargePath : List Candidate := [
  ([0, 7, 2, 8, 3, 9, 5, 12, 4, 10, 1], 2495401265154),
  ([0, 8, 4, 9, 2, 12, 3, 7, 5, 11, 1], 1171591925764),
  ([0, 9, 5, 10, 2, 7, 4, 11, 3, 12, 1], 833962156040),
  ([0, 12, 4, 8, 5, 10, 3, 11, 2, 9, 1], 705549698112),
  ([0, 8, 3, 10, 2, 11, 4, 7, 5, 12, 1], 2276912275460),
  ([0, 11, 5, 8, 2, 12, 3, 10, 4, 7, 1], 1241951306016),
  ([0, 8, 5, 11, 4, 9, 3, 7, 2, 10, 1], 1247709267972),
  ([0, 11, 3, 9, 4, 10, 2, 12, 5, 7, 1], 2274270380320),
  ([0, 7, 3, 8, 4, 11, 2, 9, 5, 10, 1], 834310637570),
  ([0, 11, 3, 8, 5, 9, 4, 12, 2, 7, 1], 431720792352),
  ([0, 7, 4, 10, 2, 9, 3, 12, 5, 11, 1], 3303518113794),
  ([0, 7, 2, 10, 5, 9, 3, 12, 4, 8, 1], 843038622210)]

private def avoidSmallPath : List Candidate := [
  ([6, 1, 8, 2, 9, 4, 12, 3, 10, 5, 7], 637970612864),
  ([6, 2, 10, 4, 8, 5, 9, 1, 11, 3, 7], 417757156352),
  ([6, 4, 11, 5, 8, 3, 10, 1, 12, 2, 7], 1245851985920),
  ([6, 3, 9, 2, 12, 5, 11, 1, 10, 4, 7], 3303386781696),
  ([6, 2, 11, 4, 12, 5, 9, 3, 8, 1, 7], 2499696673536),
  ([6, 3, 12, 5, 10, 2, 11, 4, 9, 1, 7], 2759653590272),
  ([6, 1, 12, 2, 8, 4, 9, 3, 11, 5, 7], 1171537338496),
  ([6, 5, 12, 4, 8, 1, 9, 2, 10, 3, 7], 2251674748416),
  ([6, 3, 8, 2, 11, 1, 10, 5, 9, 4, 7], 827329157120),
  ([6, 1, 8, 3, 11, 2, 9, 5, 10, 4, 7], 829541712512)]

private def atIndex (p : Candidate) (i : Nat) : Fin 13 := p.1[i]?.getD 0

private def shape (d : Nat) (s t : Fin 13) (p : Candidate) : Prop :=
  p.1.length=d+1 ∧ p.1.Nodup ∧ atIndex p 0=s ∧ atIndex p d=t ∧
    ∀ i : Fin d, cross (atIndex p i.val) (atIndex p (i.val+1)) ∧
      p.2.testBit (code (atIndex p i.val) (atIndex p (i.val+1))) = true

private instance (d : Nat) (s t : Fin 13) (p : Candidate) : Decidable (shape d s t p) := by
  unfold shape cross
  infer_instance

private def works (i j k : Nat) (p : Candidate) : Bool :=
  !(p.2.testBit i || p.2.testBit j || p.2.testBit k)

private def coverRow (paths : List Candidate) (i : Nat) : Bool :=
  (List.range' (i+1) (41-i)).all fun j=>
    (List.range' (j+1) (41-j)).all fun k=>paths.any (works i j k)

private theorem aShape : aPath.all (fun p=>decide (shape 10 0 1 p))=true := by decide +kernel
private theorem crossShape : crossPath.all (fun p=>decide (shape 11 0 6 p))=true := by decide +kernel
private theorem bShape : bPath.all (fun p=>decide (shape 12 6 7 p))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem aCover : ∀ i : Fin 42,coverRow aPath i.val=true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem crossCover : ∀ i : Fin 42,coverRow crossPath i.val=true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem bCover : ∀ i : Fin 42,coverRow bPath i.val=true := by decide +kernel

private theorem witness (missing : Finset (Fin 42)) (budget : missing.card≤3)
    (paths : List Candidate) (cover : ∀ i : Fin 42, coverRow paths i.val=true) :
    ∃ p∈paths,∀ e∈missing,p.2.testBit e.val=false := by
  obtain ⟨T,sub,_,size⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ missing) budget (by decide : 3≤(Finset.univ : Finset (Fin 42)).card)
  have ordered (a b c : Fin 42) (ab : a<b) (bc : b<c) (eq : T={a,b,c}) :
      ∃ p∈paths,∀ e∈missing,p.2.testBit e.val=false := by
    have row := List.all_eq_true.mp (cover a) b.val (List.mem_range'_1.mpr (by omega))
    have col := List.all_eq_true.mp row c.val (List.mem_range'_1.mpr (by omega))
    obtain ⟨p,hp,ok⟩ := List.any_eq_true.mp col
    have h : p.2.testBit a.val=false ∧ p.2.testBit b.val=false ∧ p.2.testBit c.val=false := by
      simpa only [works,Bool.not_eq_true',Bool.or_eq_false_iff,and_assoc] using ok
    refine ⟨p,hp,?_⟩
    intro v mem
    have all : v∈T := sub mem
    rw [eq] at all
    simp only [Finset.mem_insert,Finset.mem_singleton] at all
    rcases all with rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    exact h.2.2
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp size
  have orders : (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨
      (b<c ∧ c<a) ∨ (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by omega
  rcases orders with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · exact ordered a b c h k rfl
  · apply ordered a c b h k; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  · apply ordered b a c h k; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  · apply ordered b c a h k; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  · apply ordered c a b h k; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  apply ordered c b a h k
  ext v
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem certified (missing : Finset (Fin 42)) (budget : missing.card≤3) {d : Nat}
    {s t : Fin 13} (paths : List Candidate) (valid : paths.all (fun p=>decide (shape d s t p))=true)
    (cover : ∀ i : Fin 42,coverRow paths i.val=true) :
    ∃ l∈paths,∃ P : (cut missing).Walk s t, P.IsPath ∧ P.length=d ∧ P.support=l.1 := by
  obtain ⟨p,hp,free⟩ := witness missing budget paths cover
  have spec : shape d s t p := of_decide_eq_true (List.all_eq_true.mp valid p hp)
  obtain ⟨length,distinct,first,last,each⟩ := spec
  have ne : p.1≠[] := by intro empty; simp [empty] at length
  have oldAdj : p.1.IsChain (cut missing).Adj := by
    rw [List.isChain_iff_getElem]
    intro i range
    have hi : i<d := by omega
    have adj := each ⟨i,hi⟩
    change
      cross (atIndex p i) (atIndex p (i+1)) ∧
        p.2.testBit (code (atIndex p i) (atIndex p (i+1))) = true at adj
    simp only [atIndex,getElem?_pos p.1 i (show i<p.1.length by omega),
      getElem?_pos p.1 (i+1) range,Option.getD_some] at adj
    refine ⟨adj.1,fun e mem eq=>?_⟩
    simpa [eq,free e mem] using adj.2
  let P := Walk.ofSupport p.1 ne oldAdj
  have support : P.support=p.1 := by simp [P]
  have path : P.IsPath := by rw [Walk.isPath_def,support]; exact distinct
  have len : P.length=d := by
    have h := P.length_support
    rw [support,length] at h
    omega
  have fst : p.1.head ne=s := by
    rw [←List.getElem_zero]
    simpa only [atIndex,getElem?_pos p.1 0 (show 0<p.1.length by omega),Option.getD_some] using first
  have lst : p.1.getLast ne=t := by
    rw [List.getLast_eq_getElem]
    have i : p.1.length-1=d := by omega
    have fact : p.1[d]?=some t := by
      simpa [atIndex,getElem?_pos p.1 d (show d<p.1.length by omega)] using last
    rw [←i,getElem?_pos p.1 (p.1.length-1) (show p.1.length-1<p.1.length by omega)] at fact
    exact Option.some.inj fact
  refine ⟨p,hp,P.copy fst lst,?_,?_,?_⟩
  · simpa using path
  · simpa using len
  simpa using support

theorem prescribed (missing : Finset (Fin 42)) (budget : missing.card≤3) :
    (∃ P : (cut missing).Walk 0 1,P.IsPath ∧ P.length=10) ∧
    (∃ P : (cut missing).Walk 0 6,P.IsPath ∧ P.length=11) ∧
    (∃ P : (cut missing).Walk 6 7,P.IsPath ∧ P.length=12) :=
  ⟨(certified missing budget aPath aShape aCover).elim (fun _ h=>h.2.imp (fun _ h => ⟨h.1,h.2.1⟩)),
    (certified missing budget crossPath crossShape crossCover).elim (fun _ h=>h.2.imp (fun _ h=>⟨h.1,h.2.1⟩)),
    (certified missing budget bPath bShape bCover).elim (fun _ h=>h.2.imp (fun _ h=>⟨h.1,h.2.1⟩))⟩

private theorem avoidLargeShape : avoidLargePath.all (fun p=>decide (shape 10 0 1 p))=true := by decide +kernel
private theorem avoidSmallShape : avoidSmallPath.all (fun p=>decide (shape 10 6 7 p))=true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem avoidLargeCover : ∀ i : Fin 42,coverRow avoidLargePath i.val=true := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem avoidSmallCover : ∀ i : Fin 42,coverRow avoidSmallPath i.val=true := by decide +kernel

private theorem avoidLargeFree : avoidLargePath.all (fun p=>decide ((6 : Fin 13)∉p.1))=true := by decide +kernel
private theorem avoidSmallFree : avoidSmallPath.all (fun p=>decide ((0 : Fin 13)∉p.1))=true := by decide +kernel

theorem prescribed_avoiding (missing : Finset (Fin 42)) (budget : missing.card≤3) :
    (∃ P : (cut missing).Walk 0 1,P.IsPath ∧ P.length=10 ∧ (6 : Fin 13)∉P.support) ∧
    (∃ P : (cut missing).Walk 6 7,P.IsPath ∧ P.length=10 ∧ (0 : Fin 13)∉P.support) := by
  obtain ⟨l,mem,P,path,len,sup⟩ := certified missing budget avoidLargePath avoidLargeShape avoidLargeCover
  obtain ⟨m,mem',Q,qPath,qLen,qSup⟩ := certified missing budget avoidSmallPath avoidSmallShape avoidSmallCover
  exact ⟨⟨P,path,len,sup.symm ▸ of_decide_eq_true (List.all_eq_true.mp avoidLargeFree l mem)⟩,
    ⟨Q,qPath,qLen,qSup.symm ▸ of_decide_eq_true (List.all_eq_true.mp avoidSmallFree m mem')⟩⟩

#check prescribed
#print axioms prescribed
#print axioms prescribed_avoiding
end Erdos556External.C13F0Paths
