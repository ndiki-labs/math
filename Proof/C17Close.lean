module
import all C17Cases
import all C17Embed

namespace Erdos556External.C17Close
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice ActualOddBase
open C17ThetaProof C17ThetaTrace C17Min C17Departure
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {V : Type} {G : SimpleGraph V} {p q : Nat}

def flip {n : Nat} (i : Fin (n+1)) : Fin (n+1):= ⟨n-i.val,by omega⟩

def back (P : Path G.Adj (p+1)) : Path G.Adj (p+1):=reversed (fun _ _ h=>h.symm) P

theorem head (P : Path G.Adj (p+1)) : (back P).vertex 0=P.vertex (Fin.last p) := by
  simp [back,reversed,Fin.last]

theorem tail (P : Path G.Adj (p+1)) : (back P).vertex (Fin.last p)=P.vertex 0 := by
  simp [back,reversed,Fin.last]

theorem twice (P : Path G.Adj (p+1)) (a : Fin (p+1)) : (back P).vertex (flip a)=P.vertex a := by
  apply congrArg P.vertex
  apply Fin.ext
  change p-(p-a.val)=a.val
  omega

theorem noBack (P : Path G.Adj (p+1)) (noGrowth : ¬ExtendsBy P (16-p)) :
    ¬ExtendsBy (back P) (16-p) := by
  rintro ⟨d,lo,hi,R,h,t⟩
  exact noGrowth ⟨d,lo,hi,back R,(head R).trans (t.trans (tail P)),(tail R).trans (h.trans (head P))⟩

theorem minimal (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (short : Shortest P Q) :
    Shortest (back P) (back Q) := by
  intro d lo hi R h t apart
  apply short d lo hi (back R) ((head R).trans (t.trans (tail Q))) ((tail R).trans (h.trans (head Q)))
  intro a b e
  apply apart (flip a) (flip b)
  exact (twice P a).trans e

variable [Fintype V] {δ : Nat}

theorem left (minimum : ∀ x,δ≤degree G.Adj x)
    (margin : Fintype.card V+3≤4*δ) (stock : 12≤δ) (roof : p≤14)
    (absent : ¬(labelled G).HasCycleLength 17)
    {D : Set V} {z : V} (single : D={z})
    (P : Path (G.induce Dᶜ).Adj (p+1)) (Q : Path (G.induce Dᶜ).Adj (q+1))
    (link : G.Adj (P.vertex 0).val (P.vertex (Fin.last p)).val)
    (base : G.Adj (P.vertex 0).val z) (tip : G.Adj (P.vertex (Fin.last p)).val z)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noGrowth : ¬ExtendsBy P (16-p)) (short : Shortest P Q)
    (i j : Fin (p+1)) (enter : G.Adj (P.vertex i).val (Q.vertex 0).val)
    (leave : G.Adj (Q.vertex (Fin.last q)).val (P.vertex j).val)
    (lo : 4≤q) (hi : q≤11) (gap : Gap p i.val j.val)
    (idx : i.val+j.val≤p) : False := by
  let g:=j.val-i.val
  have relation : i.val+g=j.val := by unfold Gap at gap;dsimp [g];omega
  have shape : Gap p i.val (i.val+g) := by rw [relation];exact gap
  unfold Gap at gap
  by_cases easy : g<q+2 ∧ p+q+2≤16+g
  · exact noGrowth (C16Splice.insert (G.induce Dᶜ) P Q apart i j
      (by omega) (by omega) (by omega) enter leave)
  exact C17Embed.impossible minimum margin stock absent single P Q link base tip apart noGrowth short i j
    enter leave (by omega) relation (by
      intro W inst d H v board
      exact C17Plans.catalogue roof shape lo hi (by omega) easy board)

theorem close (minimum : ∀ x,δ≤degree G.Adj x)
    (margin : Fintype.card V+3≤4*δ) (stock : 12≤δ) (roof : p≤14)
    (absent : ¬(labelled G).HasCycleLength 17)
    {D : Set V} {z : V} (single : D={z})
    (P : Path (G.induce Dᶜ).Adj (p+1)) (Q : Path (G.induce Dᶜ).Adj (q+1))
    (link : G.Adj (P.vertex 0).val (P.vertex (Fin.last p)).val)
    (base : G.Adj (P.vertex 0).val z) (tip : G.Adj (P.vertex (Fin.last p)).val z)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noGrowth : ¬ExtendsBy P (16-p)) (short : Shortest P Q)
    (i j : Fin (p+1)) (enter : G.Adj (P.vertex i).val (Q.vertex 0).val)
    (leave : G.Adj (Q.vertex (Fin.last q)).val (P.vertex j).val)
    (lo : 4≤q) (hi : q≤11) (gap : Gap p i.val j.val) : False := by
  by_cases idx : i.val+j.val≤p
  · exact left minimum margin stock roof absent single P Q link base tip apart noGrowth short i j enter leave lo hi gap idx
  refine left minimum margin stock roof absent single (back P) (back Q) ?_ ?_ ?_
    (fun a b=>apart (flip a) (flip b)) (noBack P noGrowth) (minimal P Q short)
    (flip j) (flip i) ?_ ?_ lo hi ?_ ?_
  · rw [head,tail];exact link.symm
  · rw [head];exact tip
  · rw [tail];exact base
  · rw [twice,head];exact leave.symm
  · rw [twice,tail];exact enter.symm
  · unfold Gap at gap ⊢;dsimp [flip];omega
  dsimp [flip];omega

#print axioms close
end Erdos556External.C17Close
