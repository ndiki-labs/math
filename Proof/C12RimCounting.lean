module
import all C12RimSplice
import all RamseyC12.Counting

/-! Christian Hissibini, private. Exact edge and degree counts for
a real rim after deleting one or two prescribed exterior vertices. -/
namespace Erdos556External.C12RimCounting

open RamseyC12 C12RostaFrame C12RostaRed
set_option autoImplicit false

theorem perm_full {n : Nat} (xs : List (Fin n)) (once : xs.Nodup) (size : xs.length=n) :
    xs.Perm (List.finRange n) := by
  classical
  have card : xs.toFinset.card=Fintype.card (Fin n) := by
    rw [List.toFinset_card_of_nodup once,size,Fintype.card_fin]
  have covers := Finset.eq_univ_of_card xs.toFinset card
  apply (List.perm_ext_iff_of_nodup once (List.nodup_finRange _)).mpr
  intro x
  constructor
  · exact fun _=>List.mem_finRange _
  intro _
  exact List.mem_toFinset.mp (by rw [covers];exact Finset.mem_univ _)

theorem attachment_count {n k : Nat} (G : Graph n) (r : Rim G k) (x : Fin n) :
    G.degreeIn ((List.finRange k).map r.vertices) x=(touches r x).card := by
  classical
  let row := (List.finRange k).filter (fun j=>G.adj (r.vertices j) x)
  have counts : G.degreeIn ((List.finRange k).map r.vertices) x=row.length := by
    unfold Graph.degreeIn
    rw [List.countP_map,List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro j _
    exact G.symm _ _
  have same : row.toFinset=touches r x := by ext j;simp [row,touches]
  rw [counts,←same,List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]

theorem normalized_count {n : Nat} (G : Graph n) (f : Fin n ↪ Fin n) :
    (G.induced f f.injective).edgeCount=G.edgeCount := by
  have permutation := perm_full ((List.finRange n).map f)
    ((List.nodup_finRange _).map f.injective) (by simp)
  have same := G.edgeCountIn_induced f f.injective (List.finRange n)
  rwa [Graph.edgeCountIn_finRange,G.edgeCountIn_perm permutation,Graph.edgeCountIn_finRange] at same

theorem choose_outside {n k : Nat} {G : Graph n} (r : Rim G k) (space : k<n) :
    ∃ x,outside r x := by
  classical
  let used : Finset (Fin n) := Finset.univ.map r.vertices
  have counted : used.card=k := by simp [used]
  by_contra! failed
  have full : used=Finset.univ := by
    ext x
    simp [used]
    have notOut := failed x
    unfold outside at notOut
    push Not at notOut
    exact notOut
  rw [full,Finset.card_univ,Fintype.card_fin] at counted
  omega

theorem one_outside {n k : Nat} (G : Graph n) (r : Rim G k) (size : k+1=n)
    (x : Fin n) (away : outside r x) :
    G.edgeCount=(G.induced r.vertices r.vertices.injective).edgeCount+(touches r x).card := by
  classical
  let C := (List.finRange k).map r.vertices
  have outsider : x∉C := by
    intro inC
    obtain ⟨j,_,same⟩ := List.mem_map.mp inC
    exact away j same
  have once : (x::C).Nodup :=
    List.nodup_cons.mpr ⟨outsider,(List.nodup_finRange _).map r.vertices.injective⟩
  have cover := perm_full (x::C) once (by simpa [C,Nat.add_comm] using size)
  have edge := G.edgeCountIn_perm cover
  rw [Graph.edgeCountIn_finRange] at edge
  have exactC := G.edgeCountIn_induced r.vertices r.vertices.injective (List.finRange k)
  rw [Graph.edgeCountIn_finRange] at exactC
  change (G.induced r.vertices r.vertices.injective).edgeCount=G.edgeCountIn C at exactC
  change G.degreeIn C x+G.edgeCountIn C=G.edgeCount at edge
  rw [←exactC,attachment_count G r x] at edge
  omega

theorem two_outside {n k : Nat} (G : Graph n) (r : Rim G k) (size : k+2=n)
    (x y : Fin n) (awayX : outside r x) (awayY : outside r y) (different : x≠y)
    (adjacent : G.adj x y=true) :
    G.degree x+G.degree y=(touches r x).card+(touches r y).card+2 := by
  let C := (List.finRange k).map r.vertices
  have outsiders (z : Fin n) (fresh : outside r z) : z∉C := by
    intro h
    obtain ⟨i,_,same⟩ := List.mem_map.mp h
    exact fresh i same
  have once : (x::y::C).Nodup := List.nodup_cons.mpr
    ⟨by simp [different,outsiders x awayX],
      List.nodup_cons.mpr ⟨outsiders y awayY,(List.nodup_finRange _).map r.vertices.injective⟩⟩
  have total : (x::y::C).length=n := by simp [C];omega
  have cover := perm_full (x::y::C) once total
  have rowX := cover.countP_eq (G.adj x)
  have rowY := cover.countP_eq (G.adj y)
  have cross : G.adj y x=true := (G.symm _ _).trans adjacent
  simp only [List.countP_cons,G.loopless,adjacent,cross,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at rowX rowY
  change G.degreeIn C x+1=G.degree x at rowX
  change G.degreeIn C y+1=G.degree y at rowY
  rw [attachment_count G r x] at rowX
  rw [attachment_count G r y] at rowY
  omega

#print axioms one_outside
#print axioms two_outside

end Erdos556External.C12RimCounting
