module
import all C18ShiftData
import all C16Rows
namespace Erdos556External.C16Shift
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open C18ShiftCharge (Coordinates Fee Rows proper present)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

abbrev Index (q : Nat) := Fin (q+1)
def eligible {q : Nat} (a : Index q × Index q) : Bool := decide (0 < a.1.val ∨ a.2.val<q)
def cycleFee {q : Nat} (a : Index q × Index q) : Index q × Index q :=
  if a.2.val<q then
    (⟨(a.1.val+1)%(q+1),Nat.mod_lt _ (by omega)⟩,⟨(a.2.val+1)%(q+1),Nat.mod_lt _ (by omega)⟩)
  else if a.1.val=0 then (0,0)
  else (⟨q-1,by omega⟩,⟨a.1.val-1,by have := a.1.isLt;omega⟩)

variable {V : Type u} {p q : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}

def Pure (z : Exterior P Q apart) : Prop :=
  G.Adj (Q.vertex 0) z.val.val ∧ G.Adj (Q.vertex (Fin.last q)) z.val.val ∧
  ∀ i : Index q,0 < i.val→i.val<q→¬G.Adj (Q.vertex i) z.val.val

def Target (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) : Prop :=
  ∃ i j : Fin (q+1),i.val+1<j.val ∧ (0 < i.val ∨ j.val<q) ∧
    ∃ b c : Exterior P Q apart,C32GlobalFanRecruit.Witnesses i j b c

theorem unique (detour : ¬OutsideExtension P Q) (missing : ¬Target (G:=G) P Q apart)
    (i j : Index q) (lt : i<j) (ok : eligible (i,j)=true) (x y : Exterior P Q apart)
    (ix : G.Adj (Q.vertex i) x.val.val) (jx : G.Adj (Q.vertex j) x.val.val)
    (iy : G.Adj (Q.vertex i) y.val.val) (jy : G.Adj (Q.vertex j) y.val.val) : x=y := by
  have far : i.val+1<j.val := by
    by_contra! adjacent
    change i.val < j.val at lt
    exact ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ e=>e.symm)
        (liftOutside P Q apart) x.val x.property i j (by omega) ix.symm jx.symm)
  by_contra ne
  exact missing ⟨i,j,far,of_decide_eq_true ok,x,y,ne,ix,jx,iy,jy⟩

theorem charged (lo : 5≤q) (hi : q≤6) (detour : ¬OutsideExtension P Q)
    (i j : Index q) (lt : i<j) (x : Exterior P Q apart)
    (ix : G.Adj (Q.vertex i) x.val.val) (jx : G.Adj (Q.vertex j) x.val.val) :
    ¬G.Adj (Q.vertex (cycleFee (i,j)).1) (Q.vertex (cycleFee (i,j)).2) := by
  have available : ∃ code, proper (k:=q+1) (q:=q) id cycleFee code := by
    rcases (show q=5 ∨ q=6 by omega) with rfl|rfl
    · exact ⟨C18ShiftData.all5.code, by decide +kernel⟩
    exact ⟨C18ShiftData.all6.code, by decide +kernel⟩
  obtain ⟨code,good⟩ := available
  let f := cycleFee (i,j)
  intro edge
  change G.Adj (Q.vertex f.1) (Q.vertex f.2) at edge
  have known (a b : Fin (q+1)) (hit : present (k:=q+1) (q:=q) id f a b=true) :
      G.Adj (Q.vertex a) (Q.vertex b) := by
    rcases of_decide_eq_true hit with left|right|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C16Rows.forward Q a b left
    · exact (C16Rows.forward Q b a right).symm
    · exact edge
    exact edge.symm
  rcases good i j lt with eq|route
  · change f.1=f.2 at eq
    rw [eq] at edge
    exact G.irrefl edge
  exact C28LongChordRoute.excludes_attach G P Q apart (present (k:=q+1) id f) known
    (i,j) route detour x ⟨ix,jx⟩

#print axioms charged
#print axioms unique
end Erdos556External.C16Shift
