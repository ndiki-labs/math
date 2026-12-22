module
import all C13SixRichBridge
import all C13SixActiveCutLabels

/-! Christian Hissibini, private. All edges meeting dense marked
pieces use light rows of degree one. Remove those rows before peeling. -/
namespace Erdos556External.C13SixRichCut

open RamseyC12 C13PathsOnDisjointSets C13CliqueRestrictedEar C13CliqueSevenCorePeel
open C13PartitionEdgeLedger (directed symmetric)
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSevenBipartiteCore (Free free_mono)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem unique_row {n : Nat} {G : Graph n} {H L : Finset (Fin n)}
    (hL : Disjoint H L) (free : Free G H L) (D : C13SixMarkedComponents.Pieces G H)
    {z a : Fin n} (hz : z∈L) (ha : a∈D.rich) (za : G.adj z a=true) :
    row G H z={a} := by
  classical
  obtain ⟨S,sD,six,dense,aS⟩ := D.witness a ha
  have sH := sD.trans D.sub
  have fresh : z∉S := fun h=>Finset.disjoint_left.mp hL (sH h) hz
  have aRow : a∈row G H z := Finset.mem_filter.mpr ⟨D.sub ha,za⟩
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr aRow)
  intro b hb
  obtain ⟨bH,zb⟩ := Finset.mem_filter.mp hb
  by_contra! unequal
  have ne : a≠b := fun eq=>unequal (Finset.mem_singleton.mpr eq.symm)
  by_cases bS : b∈S
  · obtain ⟨u,hu,v,hv,⟨Q⟩⟩ := C13SixRichBridge.insert_between G S six dense aS bS ne fresh za zb
    apply free u (sH hu) v (sH hv)
    refine ⟨⟨Q.path,?_⟩⟩
    intro i
    rcases Finset.mem_insert.mp (Q.contained i) with eq|mem
    · exact Finset.mem_union_right _ (eq.symm ▸ hz)
    exact Finset.mem_union_left _ (sH mem)
  obtain ⟨y,_,⟨P⟩⟩ := C13SixTwelveRim.start G S six dense aS
  let last : Fin 6 := 4
  let Q := segment P.path 0 last (Nat.zero_le _)
  let w := P.path.vertex last
  have wS : w∈S := P.contained last
  let front : On (relation G) 4 a w (↑S : Set (Fin n)) :=
    ⟨Q.path.reframe P.path.first rfl,fun i=>by
      obtain ⟨j,_,_,eq⟩ := Q.contained i
      exact eq ▸ P.contained j⟩
  let mid : On (relation G) 0 z z {z} :=
    ⟨RamseyC9.Graph.SimplePath.single _ z,fun _=>rfl⟩
  let endpt : On (relation G) 0 b b {b} :=
    ⟨RamseyC9.Graph.SimplePath.single _ b,fun _=>rfl⟩
  have midApart : Disjoint ({z} : Set (Fin n)) (↑S : Set (Fin n)) :=
    Set.disjoint_singleton_left.mpr fresh
  have different : b≠z := fun eq=>Finset.disjoint_left.mp hL bH (eq.symm ▸ hz)
  have headApart : Disjoint ({b} : Set (Fin n)) (({z} : Set (Fin n))∪↑S) :=
    Set.disjoint_singleton_left.mpr (by simp [different,bS])
  let P5 := connect mid front midApart za
  let P6 := connect endpt P5 headApart ((G.symm _ _).trans zb)
  apply free b bH w (sH wS)
  refine ⟨⟨P6.path,?_⟩⟩
  intro i
  rcases P6.contained i with head|midOrRest
  · have eq : P6.path.vertex i=b := head
    exact Finset.mem_union_left _ (eq.symm ▸ bH)
  rcases midOrRest with midVert|sv
  · have eq : P6.path.vertex i=z := midVert
    exact Finset.mem_union_right _ (eq.symm ▸ hz)
  exact Finset.mem_union_left _ (sH sv)

private noncomputable def touched {n : Nat} (G : Graph n) (L R : Finset (Fin n)) :=
  L.filter (fun z=>∃ a∈R,G.adj z a=true)

private theorem remove {n : Nat} {G : Graph n} {H L : Finset (Fin n)}
    (apart : Disjoint H L) (free : Free G H L) (D : C13SixMarkedComponents.Pieces G H) :
    let S := touched G L D.rich
    directed G H L=S.card+directed G (H\D.rich) (L\S) := by
  classical
  intro S
  have sep : Disjoint S (L\S) :=
    Finset.disjoint_left.mpr (fun _ h old=>(Finset.mem_sdiff.mp old).2 h)
  have cover : S∪(L\S)=L := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have costs (z : Fin n) (hz : z∈S) : (row G H z).card=1 := by
    obtain ⟨zL,a,aD,za⟩ := Finset.mem_filter.mp hz
    rw [unique_row apart free D zL aD za,Finset.card_singleton]
  have kept (z : Fin n) (hz : z∈L\S) : row G H z=row G (H\D.rich) z := by
    ext a
    simp only [row,Finset.mem_filter,Finset.mem_sdiff]
    refine ⟨fun ⟨ha,e⟩=>⟨⟨ha,?_⟩,e⟩,fun ⟨⟨h,_⟩,e⟩=>⟨h,e⟩⟩
    intro aD
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,a,aD,e⟩)
  calc
    directed G H L=(∑ z∈S,(row G H z).card)+(∑ z∈L\S,(row G H z).card) := by
      rw [symmetric G H L,directed_rows,←Finset.sum_union sep,cover]
    _=S.card+directed G (H\D.rich) (L\S) := by
      rw [Finset.sum_congr rfl costs,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
      congr 1
      rw [symmetric G (H\D.rich) (L\S),directed_rows]
      exact Finset.sum_congr rfl (fun z hz=>congrArg Finset.card (kept z hz))

theorem peel {n : Nat} {G : Graph n} {H L : Finset (Fin n)}
    (apart : Disjoint H L) (free : Free G H L) (D : C13SixMarkedComponents.Pieces G H) :
    let width := H.card+L.card-6*D.count
    directed G H L≤2*width-(if 4≤width then 4 else 0) ∨
      ∃ C : Remaining G (H\D.rich) L 2 2,C.left.Nonempty ∧
        directed G H L+2*C.left.card+2*C.right.card≤directed G C.left C.right+2*width := by
  classical
  intro width
  let S := touched G L D.rich
  let H' := H\D.rich
  let L' := L\S
  have loss : H'.card+L'.card+S.card=width := by
    have h := Finset.card_sdiff_add_card_eq_card D.sub
    have l : L'.card+S.card=L.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [D.size] at h
    dsimp [width,H'] at *
    omega
  have tally : directed G H L=S.card+directed G H' L' := remove apart free D
  rcases C13CliqueSixActiveCut.peel G H' L' with stripped|⟨C,alive⟩
  · left
    unfold C13CliqueSixActiveCut.emptyCap at stripped
    split at stripped <;> split <;> omega
  right
  have lifting : directed G H' L'+2*C.left.card+2*C.right.card≤
      directed G C.left C.right+2*H'.card+2*L'.card := C.bill
  have widen := C.right_sub.trans (Finset.sdiff_subset : L'⊆L)
  let lifted : Remaining G H' L 2 2 := ⟨C.left,C.right,C.left_sub,widen,C.liveLeft,C.liveRight,by
    have plus : directed G H' L≤directed G H' L'+2*S.card := by
      have decomp : L'∪S=L := by rw [Finset.union_comm];exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have dis : Disjoint L' S := Finset.disjoint_left.mpr (fun _ hl he=>(Finset.mem_sdiff.mp hl).2 he)
      rw [symmetric G H' L,directed_rows,←decomp,Finset.sum_union dis,←directed_rows,symmetric G L' H']
      have per (x : Fin n) (hx : x∈S) : (row G H' x).card≤2 := by
        obtain ⟨xL,a,aD,xa⟩ := Finset.mem_filter.mp hx
        have sub : row G H' x⊆row G H x := Finset.filter_subset_filter _ Finset.sdiff_subset
        have one := Finset.card_le_card sub
        rw [unique_row apart free D xL aD xa,Finset.card_singleton] at one
        omega
      have bound := Finset.sum_le_sum (s:=S) per
      rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at bound
      omega
    have size : L'.card+S.card=L.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega⟩
  exact ⟨lifted,alive,by change directed G H L+2*C.left.card+2*C.right.card≤directed G C.left C.right+2*width;omega⟩

#print axioms peel
end Erdos556External.C13SixRichCut

