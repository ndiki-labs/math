module
import all EvenDeficitAnchors
import all EvenTraceAnchors
import all EvenTraceClosure
import all SeparatorDeficitRank

/-! Private Erdős #556 collaboration under Christian Hissibini.
Put the first contacts on a traced path, close it through the
residual Hamiltonian shore, then insert the rest by majority. -/
namespace Erdos556External.EvenMultipleDeficitAnchors

open RamseyC9 Finset EvenSeparatorInsertion EvenTracePath
open scoped Classical BigOperators
set_option autoImplicit false

theorem by_rank {n k p : Nat} (G : Graph n) (A S : Finset (Fin n))
    {delta budget : Nat}
    (apart : Disjoint A S) (stock : k+1≤S.card) (pop : 1≤p) (enough : p≤k+1)
    (big : 4*(p-1)+3≤A.card) (positive : 4*(p-1)<delta)
    (minimum : ∀ x∈A,delta≤G.degreeIn A.toList x)
    (bill : (EdgeDeficitBudget.missing G).edgeCountIn A.toList+
      (∑ x∈S,(missed G A x).card)≤budget)
    (anchor : ∀ i, i<p → ∀ m, m≤A.card → budget <
      (S.card-(k+1)+i+1)*m+Nat.choose (A.card-m-(4*i-2)) 2)
    (connectorCheck : ∀ i : Nat, 1 ≤ i → i < p → budget <
      (delta-(4*i-2)-1)*(delta-(4*i-2)-1))
    (close : ∀ h : Nat, h≤4*(p-1) → ∀ a : Nat, delta-h≤a → 2*a≤A.card-h →
      2*budget<(A.card-h-1-a)*a)
    (majority : ∀ j,p ≤ j → j<k+1 → 2*(budget/(S.card-(k+1)+j+1))+j<A.card) :
    ExteriorBlockReduction.ContainsExact G (A.card+(k+1)) := by
  classical
  let slack := S.card-(k+1)
  obtain ⟨f,onS,paid⟩ := SeparatorDeficitRank.rank S (fun v=>(missed G A v).card)
  let tail : Fin (k+1)↪Fin S.card :=
    ⟨fun i=>⟨slack+i.val,by have := i.isLt;dsimp [slack];omega⟩,
     fun i j eq=>Fin.ext (by have same := congrArg Fin.val eq;change slack+i.val=slack+j.val at same;omega)⟩
  let g (i : Nat) : Fin n :=
    if hi : i<k+1 then f (tail ⟨i,hi⟩) else f (tail 0)
  have inS {i : Nat} (small : i<k+1) : g i∈S := by
    simpa only [g,dite_eq_left small] using onS (tail ⟨i,small⟩)
  have inject {i j : Nat} (hi : i<k+1) (hj : j<k+1) (eq : g i=g j) : i=j := by
    simp only [g,dite_eq_left hi,dite_eq_left hj] at eq
    exact congrArg (fun x : Fin (k+1)=>x.val) (tail.injective (f.injective eq))
  let contacts (i : Nat) : Finset (Fin n) := (Finset.range i).image g
  have next (i : Nat) : contacts (i+1)=insert (g i) (contacts i) := by
    have exactRange : Finset.range (i+1)=insert i (Finset.range i) := by
      ext j
      simp only [Finset.mem_range,mem_insert]
      omega
    simp only [contacts,exactRange,Finset.image_insert]
  have inside {i : Nat} (hi : i≤k+1) : contacts i ⊆ S := by
    intro v hv
    obtain ⟨j,hj,eq⟩ := mem_image.mp hv
    have atMost := Finset.mem_range.mp hj
    exact eq ▸ inS (by omega)
  have fresh {i j : Nat} (hi : i ≤ j) (hj : j<k+1) : g j ∉ contacts i := by
    intro h
    obtain ⟨l,hl,eq⟩ := mem_image.mp h
    have old := Finset.mem_range.mp hl
    have same := inject (by omega : l<k+1) hj eq
    omega
  have counts {i : Nat} (hi : i≤k+1) : (contacts i).card=i := by
    unfold contacts
    rw [card_image_of_injOn,Finset.card_range]
    intro a ha b hb eq
    have hA := Finset.mem_range.mp ha
    have hB := Finset.mem_range.mp hb
    exact inject (by omega) (by omega) eq
  have charge {i : Nat} (hi : i<k+1) :
      (slack+i+1)*(missed G A (g i)).card ≤ ∑ x∈S,(missed G A x).card := by
    have chargeAt := paid (tail ⟨i,hi⟩)
    change (slack+i+1)*(missed G A (f (tail ⟨i,hi⟩))).card≤_ at chargeAt
    simpa only [g,dite_eq_left hi] using chargeAt
  have capInside : (EdgeDeficitBudget.missing G).edgeCountIn A.toList≤budget := by omega
  have anchorExists (i : Nat) (hi : i<p) (used : Finset (Fin n)) (small : used.card≤4*i-2) :
      ∃ x∈A,∃ y∈A,x∉used ∧ y∉used ∧ G.Adj (g i) x ∧ G.Adj (g i) y ∧ G.Adj x y := by
    have charged := charge (by omega : i<k+1)
    have joint : (EdgeDeficitBudget.missing G).edgeCountIn A.toList+
        (slack+i+1)*(missed G A (g i)).card≤budget := by omega
    apply EvenDeficitAnchors.anchor G A used (g i) joint
    intro m hm
    have more : A.card-m-(4*i-2)≤A.card-m-used.card := by omega
    have a := anchor i hi m hm
    have b := Nat.choose_le_choose 2 more
    exact a.trans_le (Nat.add_le_add_left b _)
  have traced (i : Nat) (nonzero : 1 ≤ i) (atMost : i ≤ p) :
      ∃ a b U, U⊆A ∧ a∈U ∧ b∈U ∧ a≠b ∧ U.card≤4*i-2 ∧ Nonempty (Trace G (U∪contacts i) a b) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases initial : i=0
      · subst i
        obtain ⟨x,onX,y,onY,_,_,zx,zy,xy⟩ := anchorExists 0 (by omega) ∅ (by simp)
        let U : Finset (Fin n) := {x,y}
        have diff : x≠y := fun eq=>G.loopless _ (eq.symm ▸ xy)
        have zOut : g 0∉A := fun chosen => disjoint_left.mp apart chosen (inS (by omega))
        have freshY : y∉({x,g 0} : Finset (Fin n)) := by
          simp only [mem_insert,mem_singleton,not_or]
          exact ⟨diff.symm,fun eq=>zOut (eq ▸ onY)⟩
        let P := (Trace.one (G.symmetric zx)).snoc freshY zy
        have support : insert y ({x,g 0} : Finset (Fin n))=U∪contacts 1 := by
          ext v
          simp [U,contacts,show Finset.range 1={0} by decide,or_left_comm]
        refine ⟨x,y,U,?_,by simp [U],by simp [U],diff,?_,⟨support ▸ P⟩⟩
        · intro v hv
          rcases mem_insert.mp hv with eq | old
          · exact eq.symm ▸ onX
          · exact (mem_singleton.mp old).symm ▸ onY
        · exact (card_pair diff).le
      obtain ⟨a,b,U,within,onA,onB,diff,small,⟨P⟩⟩ := ih (by omega) (by omega)
      obtain ⟨x,onX,y,onY,newX,newY,zx,zy,xy⟩ := anchorExists i (by omega) U small
      have zOut : g i∉A := fun chosen => disjoint_left.mp apart chosen (inS (by omega))
      have newZ : g i∉contacts i := fresh (by omega) (by omega)
      have disjoint : Disjoint A (contacts i) := disjoint_of_subset_right (inside (by omega)) apart
      have connector := connectorCheck i (by omega) (by omega)
      have base : delta-(4*i-2)-1≤delta-U.card-1 := by omega
      have bridge : (EdgeDeficitBudget.missing G).edgeCountIn A.toList<
          (delta-U.card-1)*(delta-U.card-1) :=
        capInside.trans_lt (connector.trans_le (Nat.mul_le_mul base base))
      obtain ⟨U',within',small',⟨Q⟩⟩ := EvenTraceAnchors.recruit G A U (contacts i)
        P within disjoint onB onX onY newX newY (fun e=>G.loopless _ (e.symm ▸ xy))
        zOut newZ zx zy minimum bridge
      have endpoint {z : Fin n} (inQ : z∈U'∪insert (g i) (contacts i)) :
          z∈A → z∈U' := by
        intro onQ
        exact (mem_union.mp inQ).resolve_right (fun hz=>disjoint_left.mp apart onQ
          (inside (by omega) ((next i).symm ▸ hz)))
      have atA := endpoint (Q.path.first ▸ Q.vertex_mem ⟨0,by omega⟩) (within onA)
      have atY := endpoint (Q.path.last ▸ Q.vertex_mem (Fin.last Q.length)) onY
      have unequal : a≠y := fun eq=>newY (eq ▸ onA)
      exact ⟨a,y,U',within',atA,atY,unequal,by omega,⟨(congrArg (fun Z=>U'∪Z) (next i)).symm ▸ Q⟩⟩
  obtain ⟨a,b,U,within,aU,bU,diff,small,⟨P⟩⟩ := traced p pop (by omega)
  have disjoint : Disjoint A (contacts p) := disjoint_of_subset_right (inside enough) apart
  have remaining := close (U.card-2) (by omega)
  obtain ⟨R⟩ := EvenTraceClosure.close G A U (contacts p) P within disjoint aU bU diff
    minimum (by omega) (by omega) capInside remaining
  let V := A∪contacts p
  have exactCard : V.card=A.card+p := by
    rw [show V=A∪contacts p by rfl,card_union_of_disjoint disjoint,counts enough]
  let B : Fin (k+1-p)↪Fin n :=
    ⟨fun i=>g (p+i.val), fun x y h=>Fin.ext (by
      have z := inject (by have := x.isLt;omega : p+x.val<k+1)
        (by have := y.isLt;omega : p+y.val<k+1) h
      omega)⟩
  have separate (i : Fin (k+1-p)) : B i∉V := by
    intro h
    have lim : p+i.val<k+1 := by have := i.isLt;omega
    exact (mem_union.mp h).elim
      (fun ha=>disjoint_left.mp apart ha (inS lim)) (fresh (by omega) lim)
  have ranks (i : Fin (k+1-p)) : 2*(missed G V (B i)).card+i.val<V.card := by
    have lim : p+i.val<k+1 := by have := i.isLt;omega
    have charged := charge lim
    change (slack+(p+i.val)+1)*(missed G A (B i)).card≤_ at charged
    have nz : 0<slack+(p+i.val)+1 := by omega
    have divided : (missed G A (B i)).card≤budget/(slack+(p+i.val)+1) := by
      apply (Nat.le_div_iff_mul_le nz).mpr
      rw [Nat.mul_comm]
      omega
    have paid := majority (p+i.val) (by omega) lim
    have addMissing := missed_union_le G A (contacts p) (B i)
    rw [counts enough] at addMissing
    change (missed G V (B i)).card ≤ (missed G A (B i)).card+p at addMissing
    rw [exactCard]
    change 2*(budget/(slack+(p+i.val)+1))+(p+i.val)<A.card at paid
    omega
  have R' : RimIn G V V.card :=
    (exactCard.trans (congrArg (fun t => A.card+t) (counts enough).symm)).symm ▸ R
  obtain ⟨F⟩ := EvenOrderedSeparator.insert_ranked G V R' (by rw [exactCard];omega) B separate ranks
  have exactLength : V.card+(k+1-p)=A.card+(k+1) := by rw [exactCard];omega
  exact exactLength ▸ F.exact

#print axioms by_rank

end Erdos556External.EvenMultipleDeficitAnchors
