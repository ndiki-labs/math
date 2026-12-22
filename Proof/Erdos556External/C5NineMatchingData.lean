module
import all Erdos556External.C5NineMatchingCertificate
import all Erdos556External.FiniteLookupTree
import all Erdos556External.StaticRupCertificate

/-! Christian Hissibini, private. Concrete witnesses and RUP rows. -/
namespace Erdos556External.C5NineMatchingData

open C5NineMatchingCertificate FiniteLookupTree KernelRupCertificate
open Erdos556 (next)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def vertices (a b c d e : Fin 9) (i : Fin 5) : Fin 9 :=
  [a,b,c,d,e][i.val]'i.isLt

private def cycle (a b c d e : Fin 9) (distinct : [a,b,c,d,e].Nodup)
    (rim : ∀ i, Allowed (vertices a b c d e i) (vertices a b c d e (next i))) :
    Witness :=
  ⟨vertices a b c d e, fun _ _ equal => Fin.ext (distinct.eq_of_getElem_eq _ _ equal), rim⟩

private def cycles000 : Tree Witness :=
  .fork 12
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 1 3 4 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 1 4 3 (by decide) (by decide)))
            (.leaf (cycle 0 2 4 1 3 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 3 1 2 4 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 1 3 5 (by decide) (by decide)))
            (.leaf (cycle 0 2 1 5 3 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 5 1 3 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 3 1 2 5 (by decide) (by decide)))
            (.leaf (cycle 0 2 1 3 6 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 2 1 6 3 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 6 1 3 (by decide) (by decide)))
            (.leaf (cycle 0 3 1 2 6 (by decide) (by decide)))))))
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 1 3 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 1 7 3 (by decide) (by decide)))
            (.leaf (cycle 0 2 7 1 3 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 3 1 2 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 1 3 8 (by decide) (by decide)))
            (.leaf (cycle 0 2 1 8 3 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 8 1 3 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 3 1 2 8 (by decide) (by decide)))
            (.leaf (cycle 0 2 4 1 5 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 2 5 1 4 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 4 1 2 5 (by decide) (by decide)))
            (.leaf (cycle 0 4 2 1 5 (by decide) (by decide)))))))

private def cycles001 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 1 4 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 1 6 4 (by decide) (by decide)))
          (.leaf (cycle 0 2 4 1 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 2 6 1 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 2 6 (by decide) (by decide)))
          (.leaf (cycle 0 4 2 1 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 1 4 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 1 7 4 (by decide) (by decide)))
          (.leaf (cycle 0 2 4 1 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 2 7 1 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 2 7 (by decide) (by decide)))
          (.leaf (cycle 0 4 2 1 7 (by decide) (by decide))))))

private def cycles002 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 1 4 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 1 8 4 (by decide) (by decide)))
          (.leaf (cycle 0 2 4 1 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 2 8 1 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 2 8 (by decide) (by decide)))
          (.leaf (cycle 0 4 2 1 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 1 5 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 1 6 5 (by decide) (by decide)))
          (.leaf (cycle 0 2 5 1 6 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 2 6 1 5 (by decide) (by decide)))
          (.leaf (cycle 0 5 1 2 6 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 5 2 1 6 (by decide) (by decide)))
          (.leaf (cycle 0 2 1 5 7 (by decide) (by decide))))))

private def cycles003 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 1 7 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 5 1 7 (by decide) (by decide)))
          (.leaf (cycle 0 2 7 1 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 5 1 2 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 2 1 7 (by decide) (by decide)))
          (.leaf (cycle 0 2 1 5 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 1 8 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 5 1 8 (by decide) (by decide)))
          (.leaf (cycle 0 2 8 1 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 5 1 2 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 2 1 8 (by decide) (by decide)))
          (.leaf (cycle 0 2 6 1 7 (by decide) (by decide))))))

private def cycles004 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 7 1 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 1 2 7 (by decide) (by decide)))
          (.leaf (cycle 0 6 2 1 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 2 1 6 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 1 8 6 (by decide) (by decide)))
          (.leaf (cycle 0 2 6 1 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 8 1 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 1 2 8 (by decide) (by decide)))
          (.leaf (cycle 0 6 2 1 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 2 1 7 8 (by decide) (by decide)))
          (.leaf (cycle 0 2 1 8 7 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 2 7 1 8 (by decide) (by decide)))
          (.leaf (cycle 0 2 8 1 7 (by decide) (by decide))))))

private def cycles005 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 7 1 2 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 7 2 1 8 (by decide) (by decide)))
          (.leaf (cycle 0 3 4 1 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 5 1 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 3 5 (by decide) (by decide)))
          (.leaf (cycle 0 4 3 1 5 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 1 4 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 1 6 4 (by decide) (by decide)))
          (.leaf (cycle 0 3 4 1 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 6 1 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 3 6 (by decide) (by decide)))
          (.leaf (cycle 0 4 3 1 6 (by decide) (by decide))))))

private def cycles006 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 1 4 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 1 7 4 (by decide) (by decide)))
          (.leaf (cycle 0 3 4 1 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 7 1 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 3 7 (by decide) (by decide)))
          (.leaf (cycle 0 4 3 1 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 1 4 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 1 8 4 (by decide) (by decide)))
          (.leaf (cycle 0 3 4 1 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 3 8 1 4 (by decide) (by decide)))
          (.leaf (cycle 0 4 1 3 8 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 4 3 1 8 (by decide) (by decide)))
          (.leaf (cycle 0 3 1 5 6 (by decide) (by decide))))))

private def cycles007 : Tree Witness :=
  .fork 12
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 3 1 6 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 3 5 1 6 (by decide) (by decide)))
            (.leaf (cycle 0 3 6 1 5 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 5 1 3 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 5 3 1 6 (by decide) (by decide)))
            (.leaf (cycle 0 3 1 5 7 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 3 1 7 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 3 5 1 7 (by decide) (by decide)))
            (.leaf (cycle 0 3 7 1 5 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 5 1 3 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 5 3 1 7 (by decide) (by decide)))
            (.leaf (cycle 0 3 1 5 8 (by decide) (by decide)))))))
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 3 1 8 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 3 5 1 8 (by decide) (by decide)))
            (.leaf (cycle 0 3 8 1 5 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 5 1 3 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 5 3 1 8 (by decide) (by decide)))
            (.leaf (cycle 0 3 6 1 7 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 3 7 1 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 6 1 3 7 (by decide) (by decide)))
            (.leaf (cycle 0 6 3 1 7 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 3 1 6 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 3 1 8 6 (by decide) (by decide)))
            (.leaf (cycle 0 3 6 1 8 (by decide) (by decide)))))))

private def cycles008 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 8 1 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 1 3 8 (by decide) (by decide)))
          (.leaf (cycle 0 6 3 1 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 1 7 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 1 8 7 (by decide) (by decide)))
          (.leaf (cycle 0 3 7 1 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 8 1 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 7 1 3 8 (by decide) (by decide)))
          (.leaf (cycle 0 7 3 1 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 1 5 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 6 5 (by decide) (by decide)))
          (.leaf (cycle 0 4 6 1 5 (by decide) (by decide))))))

private def cycles009 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 5 1 4 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 5 7 (by decide) (by decide)))
          (.leaf (cycle 0 4 1 7 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 7 1 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 1 4 7 (by decide) (by decide)))
          (.leaf (cycle 0 4 1 5 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 4 1 8 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 8 1 5 (by decide) (by decide)))
          (.leaf (cycle 0 5 1 4 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 4 6 1 7 (by decide) (by decide)))
          (.leaf (cycle 0 4 7 1 6 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 6 1 4 7 (by decide) (by decide)))
          (.leaf (cycle 0 6 4 1 7 (by decide) (by decide))))))

private def cycles010 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 4 1 6 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 8 6 (by decide) (by decide)))
          (.leaf (cycle 0 4 6 1 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 8 1 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 1 4 8 (by decide) (by decide)))
          (.leaf (cycle 0 6 4 1 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 4 1 7 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 1 8 7 (by decide) (by decide)))
          (.leaf (cycle 0 4 7 1 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 8 1 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 7 1 4 8 (by decide) (by decide)))
          (.leaf (cycle 0 7 4 1 8 (by decide) (by decide))))))

private def cycles011 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 5 6 1 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 7 1 6 (by decide) (by decide)))
          (.leaf (cycle 0 6 1 5 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 6 5 1 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 1 6 8 (by decide) (by decide)))
          (.leaf (cycle 0 5 1 8 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 5 6 1 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 8 1 6 (by decide) (by decide)))
          (.leaf (cycle 0 6 1 5 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 6 5 1 8 (by decide) (by decide)))
          (.leaf (cycle 0 5 1 7 8 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 5 1 8 7 (by decide) (by decide)))
          (.leaf (cycle 0 5 7 1 8 (by decide) (by decide))))))

private def cycles012 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 5 8 1 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 7 1 5 8 (by decide) (by decide)))
          (.leaf (cycle 0 7 5 1 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 6 1 7 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 1 8 7 (by decide) (by decide)))
          (.leaf (cycle 0 6 8 1 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 7 1 6 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 4 3 5 (by decide) (by decide)))
          (.leaf (cycle 0 2 5 3 4 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 4 2 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 5 2 4 (by decide) (by decide)))
          (.leaf (cycle 0 2 4 3 6 (by decide) (by decide))))))

private def cycles013 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 4 6 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 6 3 4 (by decide) (by decide)))
          (.leaf (cycle 0 2 6 4 3 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 4 2 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 6 2 4 (by decide) (by decide)))
          (.leaf (cycle 0 2 4 3 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 4 7 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 7 3 4 (by decide) (by decide)))
          (.leaf (cycle 0 2 7 4 3 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 3 4 2 7 (by decide) (by decide)))
          (.leaf (cycle 0 3 7 2 4 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 2 4 3 8 (by decide) (by decide)))
          (.leaf (cycle 0 2 4 8 3 (by decide) (by decide))))))

private def cycles014 : Tree Witness :=
  .fork 12
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 8 3 4 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 8 4 3 (by decide) (by decide)))
            (.leaf (cycle 0 3 4 2 8 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 3 8 2 4 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 5 3 6 (by decide) (by decide)))
            (.leaf (cycle 0 2 5 6 3 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 6 3 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 6 5 3 (by decide) (by decide)))
            (.leaf (cycle 0 3 5 2 6 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 3 6 2 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 5 3 7 (by decide) (by decide)))
            (.leaf (cycle 0 2 5 7 3 (by decide) (by decide)))))))
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 7 3 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 7 5 3 (by decide) (by decide)))
            (.leaf (cycle 0 3 5 2 7 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 3 7 2 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 5 3 8 (by decide) (by decide)))
            (.leaf (cycle 0 2 5 8 3 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 8 3 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 8 5 3 (by decide) (by decide)))
            (.leaf (cycle 0 3 5 2 8 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 3 8 2 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 6 3 7 (by decide) (by decide)))
            (.leaf (cycle 0 2 7 3 6 (by decide) (by decide)))))))

private def cycles015 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 6 2 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 7 2 6 (by decide) (by decide)))
          (.leaf (cycle 0 2 6 3 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 2 6 8 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 8 3 6 (by decide) (by decide)))
          (.leaf (cycle 0 2 8 6 3 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 6 2 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 8 2 6 (by decide) (by decide)))
          (.leaf (cycle 0 2 7 3 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 2 7 8 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 8 3 7 (by decide) (by decide)))
          (.leaf (cycle 0 2 8 7 3 (by decide) (by decide))))))

private def cycles016 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 7 2 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 8 2 7 (by decide) (by decide)))
          (.leaf (cycle 0 2 4 6 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 2 5 6 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 2 5 6 (by decide) (by decide)))
          (.leaf (cycle 0 4 2 6 5 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 4 6 2 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 2 4 6 (by decide) (by decide)))
          (.leaf (cycle 0 2 4 7 5 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 2 5 7 4 (by decide) (by decide)))
          (.leaf (cycle 0 4 2 5 7 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 4 2 7 5 (by decide) (by decide)))
          (.leaf (cycle 0 4 7 2 5 (by decide) (by decide))))))

private def cycles017 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 5 2 4 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 4 8 5 (by decide) (by decide)))
          (.leaf (cycle 0 2 5 8 4 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 2 5 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 2 8 5 (by decide) (by decide)))
          (.leaf (cycle 0 4 8 2 5 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 5 2 4 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 6 4 7 (by decide) (by decide)))
          (.leaf (cycle 0 2 7 4 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 6 2 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 7 2 6 (by decide) (by decide)))
          (.leaf (cycle 0 6 2 4 7 (by decide) (by decide))))))

private def cycles018 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 6 4 2 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 4 6 8 (by decide) (by decide)))
          (.leaf (cycle 0 2 4 8 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 2 6 4 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 6 8 4 (by decide) (by decide)))
          (.leaf (cycle 0 2 8 4 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 8 6 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 2 6 8 (by decide) (by decide)))
          (.leaf (cycle 0 4 2 8 6 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 4 6 2 8 (by decide) (by decide)))
          (.leaf (cycle 0 4 8 2 6 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 6 2 4 8 (by decide) (by decide)))
          (.leaf (cycle 0 6 4 2 8 (by decide) (by decide))))))

private def cycles019 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 4 7 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 4 8 7 (by decide) (by decide)))
          (.leaf (cycle 0 2 7 4 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 2 7 8 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 8 4 7 (by decide) (by decide)))
          (.leaf (cycle 0 2 8 7 4 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 4 2 7 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 2 8 7 (by decide) (by decide)))
          (.leaf (cycle 0 4 7 2 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 8 2 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 7 2 4 8 (by decide) (by decide)))
          (.leaf (cycle 0 7 4 2 8 (by decide) (by decide))))))

private def cycles020 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 6 5 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 7 5 6 (by decide) (by decide)))
          (.leaf (cycle 0 5 6 2 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 5 7 2 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 2 5 7 (by decide) (by decide)))
          (.leaf (cycle 0 6 5 2 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 2 5 6 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 2 5 8 6 (by decide) (by decide)))
          (.leaf (cycle 0 2 6 5 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 2 6 8 5 (by decide) (by decide)))
          (.leaf (cycle 0 2 8 5 6 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 2 8 6 5 (by decide) (by decide)))
          (.leaf (cycle 0 5 2 6 8 (by decide) (by decide))))))

private def cycles021 : Tree Witness :=
  .fork 12
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 5 2 8 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 5 6 2 8 (by decide) (by decide)))
            (.leaf (cycle 0 5 8 2 6 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 6 2 5 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 6 5 2 8 (by decide) (by decide)))
            (.leaf (cycle 0 2 5 7 8 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 5 8 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 7 5 8 (by decide) (by decide)))
            (.leaf (cycle 0 2 7 8 5 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 2 8 5 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 2 8 7 5 (by decide) (by decide)))
            (.leaf (cycle 0 5 2 7 8 (by decide) (by decide)))))))
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 5 2 8 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 5 7 2 8 (by decide) (by decide)))
            (.leaf (cycle 0 5 8 2 7 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 7 2 5 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 7 5 2 8 (by decide) (by decide)))
            (.leaf (cycle 0 2 6 8 7 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 2 7 8 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 6 2 7 8 (by decide) (by decide)))
            (.leaf (cycle 0 6 2 8 7 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 6 8 2 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 7 2 6 8 (by decide) (by decide)))
            (.leaf (cycle 0 3 4 6 5 (by decide) (by decide)))))))

private def cycles022 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 5 6 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 3 5 6 (by decide) (by decide)))
          (.leaf (cycle 0 4 3 6 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 6 3 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 3 4 6 (by decide) (by decide)))
          (.leaf (cycle 0 3 4 7 5 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 5 7 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 3 5 7 (by decide) (by decide)))
          (.leaf (cycle 0 4 3 7 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 7 3 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 3 4 7 (by decide) (by decide)))
          (.leaf (cycle 0 3 4 8 5 (by decide) (by decide))))))

private def cycles023 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 5 8 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 3 5 8 (by decide) (by decide)))
          (.leaf (cycle 0 4 3 8 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 4 8 3 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 3 4 8 (by decide) (by decide)))
          (.leaf (cycle 0 3 6 4 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 7 4 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 6 3 7 (by decide) (by decide)))
          (.leaf (cycle 0 4 7 3 6 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 6 3 4 7 (by decide) (by decide)))
          (.leaf (cycle 0 6 4 3 7 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 3 4 6 8 (by decide) (by decide)))
          (.leaf (cycle 0 3 4 8 6 (by decide) (by decide))))))

private def cycles024 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 6 4 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 6 8 4 (by decide) (by decide)))
          (.leaf (cycle 0 3 8 4 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 8 6 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 3 6 8 (by decide) (by decide)))
          (.leaf (cycle 0 4 3 8 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 4 6 3 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 8 3 6 (by decide) (by decide)))
          (.leaf (cycle 0 6 3 4 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 6 4 3 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 4 7 8 (by decide) (by decide)))
          (.leaf (cycle 0 3 4 8 7 (by decide) (by decide))))))

private def cycles025 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 7 4 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 7 8 4 (by decide) (by decide)))
          (.leaf (cycle 0 3 8 4 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 8 7 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 3 7 8 (by decide) (by decide)))
          (.leaf (cycle 0 4 3 8 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 4 7 3 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 8 3 7 (by decide) (by decide)))
          (.leaf (cycle 0 7 3 4 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 7 4 3 8 (by decide) (by decide)))
          (.leaf (cycle 0 3 6 5 7 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 3 7 5 6 (by decide) (by decide)))
          (.leaf (cycle 0 5 6 3 7 (by decide) (by decide))))))

private def cycles026 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 5 7 3 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 3 5 7 (by decide) (by decide)))
          (.leaf (cycle 0 6 5 3 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 5 6 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 5 8 6 (by decide) (by decide)))
          (.leaf (cycle 0 3 6 5 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 6 8 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 8 5 6 (by decide) (by decide)))
          (.leaf (cycle 0 3 8 6 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 5 3 6 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 3 8 6 (by decide) (by decide)))
          (.leaf (cycle 0 5 6 3 8 (by decide) (by decide))))))

private def cycles027 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 5 8 3 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 3 5 8 (by decide) (by decide)))
          (.leaf (cycle 0 6 5 3 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 3 5 7 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 5 8 7 (by decide) (by decide)))
          (.leaf (cycle 0 3 7 5 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 3 7 8 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 3 8 5 7 (by decide) (by decide)))
          (.leaf (cycle 0 3 8 7 5 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 0 5 3 7 8 (by decide) (by decide)))
          (.leaf (cycle 0 5 3 8 7 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 0 5 7 3 8 (by decide) (by decide)))
          (.leaf (cycle 0 5 8 3 7 (by decide) (by decide))))))

private def cycles028 : Tree Witness :=
  .fork 12
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 7 3 5 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 7 5 3 8 (by decide) (by decide)))
            (.leaf (cycle 0 3 6 8 7 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 3 7 8 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 6 3 7 8 (by decide) (by decide)))
            (.leaf (cycle 0 6 3 8 7 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 6 8 3 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 7 3 6 8 (by decide) (by decide)))
            (.leaf (cycle 0 4 6 5 7 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 4 7 5 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 5 6 4 7 (by decide) (by decide)))
            (.leaf (cycle 0 5 7 4 6 (by decide) (by decide)))))))
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 4 6 5 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 4 6 8 5 (by decide) (by decide)))
            (.leaf (cycle 0 4 8 5 6 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 4 8 6 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 5 6 4 8 (by decide) (by decide)))
            (.leaf (cycle 0 5 8 4 6 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 0 4 7 5 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 4 7 8 5 (by decide) (by decide)))
            (.leaf (cycle 0 4 8 5 7 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 0 4 8 7 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 0 5 7 4 8 (by decide) (by decide)))
            (.leaf (cycle 0 5 8 4 7 (by decide) (by decide)))))))

private def cycles029 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 4 6 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 4 7 8 6 (by decide) (by decide)))
          (.leaf (cycle 0 6 4 7 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 6 4 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 8 4 7 (by decide) (by decide)))
          (.leaf (cycle 0 7 4 6 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 0 5 6 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 5 7 8 6 (by decide) (by decide)))
          (.leaf (cycle 0 6 5 7 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 0 6 5 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 0 6 8 5 7 (by decide) (by decide)))
          (.leaf (cycle 0 7 5 6 8 (by decide) (by decide))))))

private def cycles030 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 4 3 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 5 3 4 (by decide) (by decide)))
          (.leaf (cycle 1 3 4 2 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 3 5 2 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 4 3 6 (by decide) (by decide)))
          (.leaf (cycle 1 2 4 6 3 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 6 3 4 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 6 4 3 (by decide) (by decide)))
          (.leaf (cycle 1 3 4 2 6 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 1 3 6 2 4 (by decide) (by decide)))
          (.leaf (cycle 1 2 4 3 7 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 1 2 4 7 3 (by decide) (by decide)))
          (.leaf (cycle 1 2 7 3 4 (by decide) (by decide))))))

private def cycles031 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 7 4 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 4 2 7 (by decide) (by decide)))
          (.leaf (cycle 1 3 7 2 4 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 2 4 3 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 4 8 3 (by decide) (by decide)))
          (.leaf (cycle 1 2 8 3 4 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 8 4 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 4 2 8 (by decide) (by decide)))
          (.leaf (cycle 1 3 8 2 4 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 2 5 3 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 5 6 3 (by decide) (by decide)))
          (.leaf (cycle 1 2 6 3 5 (by decide) (by decide))))))

private def cycles032 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 6 5 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 5 2 6 (by decide) (by decide)))
          (.leaf (cycle 1 3 6 2 5 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 2 5 3 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 5 7 3 (by decide) (by decide)))
          (.leaf (cycle 1 2 7 3 5 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 7 5 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 5 2 7 (by decide) (by decide)))
          (.leaf (cycle 1 3 7 2 5 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 1 2 5 3 8 (by decide) (by decide)))
          (.leaf (cycle 1 2 5 8 3 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 1 2 8 3 5 (by decide) (by decide)))
          (.leaf (cycle 1 2 8 5 3 (by decide) (by decide))))))

private def cycles033 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 3 5 2 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 8 2 5 (by decide) (by decide)))
          (.leaf (cycle 1 2 6 3 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 2 7 3 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 6 2 7 (by decide) (by decide)))
          (.leaf (cycle 1 3 7 2 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 6 3 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 6 8 3 (by decide) (by decide)))
          (.leaf (cycle 1 2 8 3 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 2 8 6 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 6 2 8 (by decide) (by decide)))
          (.leaf (cycle 1 3 8 2 6 (by decide) (by decide))))))

private def cycles034 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 7 3 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 7 8 3 (by decide) (by decide)))
          (.leaf (cycle 1 2 8 3 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 2 8 7 3 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 7 2 8 (by decide) (by decide)))
          (.leaf (cycle 1 3 8 2 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 4 6 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 5 6 4 (by decide) (by decide)))
          (.leaf (cycle 1 4 2 5 6 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 1 4 2 6 5 (by decide) (by decide)))
          (.leaf (cycle 1 4 6 2 5 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 1 5 2 4 6 (by decide) (by decide)))
          (.leaf (cycle 1 2 4 7 5 (by decide) (by decide))))))

private def cycles035 : Tree Witness :=
  .fork 12
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 1 2 5 7 4 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 4 2 5 7 (by decide) (by decide)))
            (.leaf (cycle 1 4 2 7 5 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 1 4 7 2 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 5 2 4 7 (by decide) (by decide)))
            (.leaf (cycle 1 2 4 8 5 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 1 2 5 8 4 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 4 2 5 8 (by decide) (by decide)))
            (.leaf (cycle 1 4 2 8 5 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 1 4 8 2 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 5 2 4 8 (by decide) (by decide)))
            (.leaf (cycle 1 2 6 4 7 (by decide) (by decide)))))))
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 1 2 7 4 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 4 6 2 7 (by decide) (by decide)))
            (.leaf (cycle 1 4 7 2 6 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 1 6 2 4 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 6 4 2 7 (by decide) (by decide)))
            (.leaf (cycle 1 2 4 6 8 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 1 2 4 8 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 2 6 4 8 (by decide) (by decide)))
            (.leaf (cycle 1 2 6 8 4 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 1 2 8 4 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 2 8 6 4 (by decide) (by decide)))
            (.leaf (cycle 1 4 2 6 8 (by decide) (by decide)))))))

private def cycles036 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 4 2 8 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 4 6 2 8 (by decide) (by decide)))
          (.leaf (cycle 1 4 8 2 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 6 2 4 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 6 4 2 8 (by decide) (by decide)))
          (.leaf (cycle 1 2 4 7 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 4 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 7 4 8 (by decide) (by decide)))
          (.leaf (cycle 1 2 7 8 4 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 2 8 4 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 8 7 4 (by decide) (by decide)))
          (.leaf (cycle 1 4 2 7 8 (by decide) (by decide))))))

private def cycles037 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 4 2 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 4 7 2 8 (by decide) (by decide)))
          (.leaf (cycle 1 4 8 2 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 7 2 4 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 7 4 2 8 (by decide) (by decide)))
          (.leaf (cycle 1 2 6 5 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 7 5 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 6 2 7 (by decide) (by decide)))
          (.leaf (cycle 1 5 7 2 6 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 1 6 2 5 7 (by decide) (by decide)))
          (.leaf (cycle 1 6 5 2 7 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 1 2 5 6 8 (by decide) (by decide)))
          (.leaf (cycle 1 2 5 8 6 (by decide) (by decide))))))

private def cycles038 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 6 5 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 6 8 5 (by decide) (by decide)))
          (.leaf (cycle 1 2 8 5 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 2 8 6 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 2 6 8 (by decide) (by decide)))
          (.leaf (cycle 1 5 2 8 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 5 6 2 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 8 2 6 (by decide) (by decide)))
          (.leaf (cycle 1 6 2 5 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 6 5 2 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 5 7 8 (by decide) (by decide)))
          (.leaf (cycle 1 2 5 8 7 (by decide) (by decide))))))

private def cycles039 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 2 7 5 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 2 7 8 5 (by decide) (by decide)))
          (.leaf (cycle 1 2 8 5 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 2 8 7 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 2 7 8 (by decide) (by decide)))
          (.leaf (cycle 1 5 2 8 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 5 7 2 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 8 2 7 (by decide) (by decide)))
          (.leaf (cycle 1 7 2 5 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 1 7 5 2 8 (by decide) (by decide)))
          (.leaf (cycle 1 2 6 8 7 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 1 2 7 8 6 (by decide) (by decide)))
          (.leaf (cycle 1 6 2 7 8 (by decide) (by decide))))))

private def cycles040 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 6 2 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 6 8 2 7 (by decide) (by decide)))
          (.leaf (cycle 1 7 2 6 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 3 4 6 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 5 6 4 (by decide) (by decide)))
          (.leaf (cycle 1 4 3 5 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 4 3 6 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 4 6 3 5 (by decide) (by decide)))
          (.leaf (cycle 1 5 3 4 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 3 4 7 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 5 7 4 (by decide) (by decide)))
          (.leaf (cycle 1 4 3 5 7 (by decide) (by decide))))))

private def cycles041 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 4 3 7 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 4 7 3 5 (by decide) (by decide)))
          (.leaf (cycle 1 5 3 4 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 3 4 8 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 5 8 4 (by decide) (by decide)))
          (.leaf (cycle 1 4 3 5 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 4 3 8 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 4 8 3 5 (by decide) (by decide)))
          (.leaf (cycle 1 5 3 4 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 1 3 6 4 7 (by decide) (by decide)))
          (.leaf (cycle 1 3 7 4 6 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 1 4 6 3 7 (by decide) (by decide)))
          (.leaf (cycle 1 4 7 3 6 (by decide) (by decide))))))

private def cycles042 : Tree Witness :=
  .fork 12
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 1 6 3 4 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 6 4 3 7 (by decide) (by decide)))
            (.leaf (cycle 1 3 4 6 8 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 1 3 4 8 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 3 6 4 8 (by decide) (by decide)))
            (.leaf (cycle 1 3 6 8 4 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 1 3 8 4 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 3 8 6 4 (by decide) (by decide)))
            (.leaf (cycle 1 4 3 6 8 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 1 4 3 8 6 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 4 6 3 8 (by decide) (by decide)))
            (.leaf (cycle 1 4 8 3 6 (by decide) (by decide)))))))
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 1 6 3 4 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 6 4 3 8 (by decide) (by decide)))
            (.leaf (cycle 1 3 4 7 8 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 1 3 4 8 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 3 7 4 8 (by decide) (by decide)))
            (.leaf (cycle 1 3 7 8 4 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 1 3 8 4 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 3 8 7 4 (by decide) (by decide)))
            (.leaf (cycle 1 4 3 7 8 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 1 4 3 8 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 1 4 7 3 8 (by decide) (by decide)))
            (.leaf (cycle 1 4 8 3 7 (by decide) (by decide)))))))

private def cycles043 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 7 3 4 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 7 4 3 8 (by decide) (by decide)))
          (.leaf (cycle 1 3 6 5 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 3 7 5 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 6 3 7 (by decide) (by decide)))
          (.leaf (cycle 1 5 7 3 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 6 3 5 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 6 5 3 7 (by decide) (by decide)))
          (.leaf (cycle 1 3 5 6 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 3 5 8 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 6 5 8 (by decide) (by decide)))
          (.leaf (cycle 1 3 6 8 5 (by decide) (by decide))))))

private def cycles044 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 3 8 5 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 8 6 5 (by decide) (by decide)))
          (.leaf (cycle 1 5 3 6 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 5 3 8 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 6 3 8 (by decide) (by decide)))
          (.leaf (cycle 1 5 8 3 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 6 3 5 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 6 5 3 8 (by decide) (by decide)))
          (.leaf (cycle 1 3 5 7 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 1 3 5 8 7 (by decide) (by decide)))
          (.leaf (cycle 1 3 7 5 8 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 1 3 7 8 5 (by decide) (by decide)))
          (.leaf (cycle 1 3 8 5 7 (by decide) (by decide))))))

private def cycles045 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 3 8 7 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 3 7 8 (by decide) (by decide)))
          (.leaf (cycle 1 5 3 8 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 5 7 3 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 8 3 7 (by decide) (by decide)))
          (.leaf (cycle 1 7 3 5 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 7 5 3 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 3 6 8 7 (by decide) (by decide)))
          (.leaf (cycle 1 3 7 8 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 6 3 7 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 6 3 8 7 (by decide) (by decide)))
          (.leaf (cycle 1 6 8 3 7 (by decide) (by decide))))))

private def cycles046 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 7 3 6 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 4 6 5 7 (by decide) (by decide)))
          (.leaf (cycle 1 4 7 5 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 5 6 4 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 7 4 6 (by decide) (by decide)))
          (.leaf (cycle 1 4 6 5 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 4 6 8 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 4 8 5 6 (by decide) (by decide)))
          (.leaf (cycle 1 4 8 6 5 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 1 5 6 4 8 (by decide) (by decide)))
          (.leaf (cycle 1 5 8 4 6 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 1 4 7 5 8 (by decide) (by decide)))
          (.leaf (cycle 1 4 7 8 5 (by decide) (by decide))))))

private def cycles047 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 4 8 5 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 4 8 7 5 (by decide) (by decide)))
          (.leaf (cycle 1 5 7 4 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 5 8 4 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 4 6 8 7 (by decide) (by decide)))
          (.leaf (cycle 1 4 7 8 6 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 6 4 7 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 6 4 8 7 (by decide) (by decide)))
          (.leaf (cycle 1 6 8 4 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 7 4 6 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 5 6 8 7 (by decide) (by decide)))
          (.leaf (cycle 1 5 7 8 6 (by decide) (by decide))))))

private def cycles048 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 1 6 5 7 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 1 6 5 8 7 (by decide) (by decide)))
          (.leaf (cycle 1 6 8 5 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 1 7 5 6 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 4 3 5 6 (by decide) (by decide)))
          (.leaf (cycle 2 4 3 6 5 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 2 4 6 3 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 5 3 4 6 (by decide) (by decide)))
          (.leaf (cycle 2 4 3 5 7 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 2 4 3 7 5 (by decide) (by decide)))
          (.leaf (cycle 2 4 7 3 5 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 2 5 3 4 7 (by decide) (by decide)))
          (.leaf (cycle 2 4 3 5 8 (by decide) (by decide))))))

private def cycles049 : Tree Witness :=
  .fork 12
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 2 4 3 8 5 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 2 4 8 3 5 (by decide) (by decide)))
            (.leaf (cycle 2 5 3 4 8 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 2 4 6 3 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 2 4 7 3 6 (by decide) (by decide)))
            (.leaf (cycle 2 6 3 4 7 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 2 6 4 3 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 2 4 3 6 8 (by decide) (by decide)))
            (.leaf (cycle 2 4 3 8 6 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 2 4 6 3 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 2 4 8 3 6 (by decide) (by decide)))
            (.leaf (cycle 2 6 3 4 8 (by decide) (by decide)))))))
    (.fork 6
      (.fork 3
        (.fork 1
          (.leaf (cycle 2 6 4 3 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 2 4 3 7 8 (by decide) (by decide)))
            (.leaf (cycle 2 4 3 8 7 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 2 4 7 3 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 2 4 8 3 7 (by decide) (by decide)))
            (.leaf (cycle 2 7 3 4 8 (by decide) (by decide))))))
      (.fork 3
        (.fork 1
          (.leaf (cycle 2 7 4 3 8 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 2 5 6 3 7 (by decide) (by decide)))
            (.leaf (cycle 2 5 7 3 6 (by decide) (by decide)))))
        (.fork 1
          (.leaf (cycle 2 6 3 5 7 (by decide) (by decide)))
          (.fork 1
            (.leaf (cycle 2 6 5 3 7 (by decide) (by decide)))
            (.leaf (cycle 2 5 3 6 8 (by decide) (by decide)))))))

private def cycles050 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 2 5 3 8 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 5 6 3 8 (by decide) (by decide)))
          (.leaf (cycle 2 5 8 3 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 2 6 3 5 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 6 5 3 8 (by decide) (by decide)))
          (.leaf (cycle 2 5 3 7 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 2 5 3 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 5 7 3 8 (by decide) (by decide)))
          (.leaf (cycle 2 5 8 3 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 2 7 3 5 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 7 5 3 8 (by decide) (by decide)))
          (.leaf (cycle 2 6 3 7 8 (by decide) (by decide))))))

private def cycles051 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 2 6 3 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 6 8 3 7 (by decide) (by decide)))
          (.leaf (cycle 2 7 3 6 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 2 4 6 5 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 4 7 5 6 (by decide) (by decide)))
          (.leaf (cycle 2 5 6 4 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 2 5 7 4 6 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 4 6 5 8 (by decide) (by decide)))
          (.leaf (cycle 2 4 6 8 5 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 2 4 8 5 6 (by decide) (by decide)))
          (.leaf (cycle 2 4 8 6 5 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 2 5 6 4 8 (by decide) (by decide)))
          (.leaf (cycle 2 5 8 4 6 (by decide) (by decide))))))

private def cycles052 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 2 4 7 5 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 4 7 8 5 (by decide) (by decide)))
          (.leaf (cycle 2 4 8 5 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 2 4 8 7 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 5 7 4 8 (by decide) (by decide)))
          (.leaf (cycle 2 5 8 4 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 2 4 6 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 4 7 8 6 (by decide) (by decide)))
          (.leaf (cycle 2 6 4 7 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 2 6 4 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 6 8 4 7 (by decide) (by decide)))
          (.leaf (cycle 2 7 4 6 8 (by decide) (by decide))))))

private def cycles053 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 2 5 6 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 5 7 8 6 (by decide) (by decide)))
          (.leaf (cycle 2 6 5 7 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 2 6 5 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 2 6 8 5 7 (by decide) (by decide)))
          (.leaf (cycle 2 7 5 6 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 3 4 6 5 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 3 4 7 5 6 (by decide) (by decide)))
          (.leaf (cycle 3 5 6 4 7 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 3 5 7 4 6 (by decide) (by decide)))
          (.leaf (cycle 3 4 6 5 8 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 3 4 6 8 5 (by decide) (by decide)))
          (.leaf (cycle 3 4 8 5 6 (by decide) (by decide))))))

private def cycles054 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 3 4 8 6 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 3 5 6 4 8 (by decide) (by decide)))
          (.leaf (cycle 3 5 8 4 6 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 3 4 7 5 8 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 3 4 7 8 5 (by decide) (by decide)))
          (.leaf (cycle 3 4 8 5 7 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 3 4 8 7 5 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 3 5 7 4 8 (by decide) (by decide)))
          (.leaf (cycle 3 5 8 4 7 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 3 4 6 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 3 4 7 8 6 (by decide) (by decide)))
          (.leaf (cycle 3 6 4 7 8 (by decide) (by decide))))))

private def cycles055 : Tree Witness :=
  .fork 6
    (.fork 3
      (.fork 1
        (.leaf (cycle 3 6 4 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 3 6 8 4 7 (by decide) (by decide)))
          (.leaf (cycle 3 7 4 6 8 (by decide) (by decide)))))
      (.fork 1
        (.leaf (cycle 3 5 6 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 3 5 7 8 6 (by decide) (by decide)))
          (.leaf (cycle 3 6 5 7 8 (by decide) (by decide))))))
    (.fork 3
      (.fork 1
        (.leaf (cycle 3 6 5 8 7 (by decide) (by decide)))
        (.fork 1
          (.leaf (cycle 3 6 8 5 7 (by decide) (by decide)))
          (.leaf (cycle 3 7 5 6 8 (by decide) (by decide)))))
      (.fork 2
        (.fork 1
          (.leaf (cycle 4 6 5 7 8 (by decide) (by decide)))
          (.leaf (cycle 4 6 5 8 7 (by decide) (by decide))))
        (.fork 1
          (.leaf (cycle 4 6 8 5 7 (by decide) (by decide)))
          (.leaf (cycle 4 7 5 6 8 (by decide) (by decide))))))

def cycles : Tree Witness := (.fork 396 (.fork 198 (.fork 99 (.fork 49 (.fork 24 cycles000 (.fork 12 cycles001 cycles002)) (.fork 25 (.fork 12 cycles003 cycles004) (.fork 12 cycles005 cycles006))) (.fork 49 (.fork 24 cycles007 (.fork 12 cycles008 cycles009)) (.fork 25 (.fork 12 cycles010 cycles011) (.fork 12 cycles012 cycles013)))) (.fork 99 (.fork 49 (.fork 24 cycles014 (.fork 12 cycles015 cycles016)) (.fork 25 (.fork 12 cycles017 cycles018) (.fork 12 cycles019 cycles020))) (.fork 49 (.fork 24 cycles021 (.fork 12 cycles022 cycles023)) (.fork 25 (.fork 12 cycles024 cycles025) (.fork 12 cycles026 cycles027))))) (.fork 198 (.fork 99 (.fork 49 (.fork 24 cycles028 (.fork 12 cycles029 cycles030)) (.fork 25 (.fork 12 cycles031 cycles032) (.fork 12 cycles033 cycles034))) (.fork 49 (.fork 24 cycles035 (.fork 12 cycles036 cycles037)) (.fork 25 (.fork 12 cycles038 cycles039) (.fork 12 cycles040 cycles041)))) (.fork 99 (.fork 49 (.fork 24 cycles042 (.fork 12 cycles043 cycles044)) (.fork 25 (.fork 12 cycles045 cycles046) (.fork 12 cycles047 cycles048))) (.fork 49 (.fork 24 cycles049 (.fork 12 cycles050 cycles051)) (.fork 25 (.fork 12 cycles052 cycles053) (.fork 12 cycles054 cycles055))))))

private def steps000 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(31,true),(33,true),(43,true),(51,false),(52,false),(62,false),(71,false)],[1512,1518,1397]⟩))
          (.leaf (⟨[(25,true),(31,true),(34,true),(33,true),(43,true),(42,true),(44,false),(51,false),(53,false)],[1397,1393,1476]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(34,true),(33,true),(43,true),(44,false),(52,false),(53,false),(62,false)],[1516,1488,1395]⟩))
          (.leaf (⟨[(17,false),(31,false),(22,false),(25,true),(34,true),(35,false),(51,false),(52,false),(71,false)],[1568,1360,896,947]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,true),(17,true),(32,true),(24,true),(31,false),(22,false),(25,true),(34,true),(33,true),(35,false),(43,true),(44,false),(53,false)],[1065,973,1174,898,913]⟩))
          (.leaf (⟨[(11,true),(32,true),(23,true),(34,true),(33,true),(51,false),(53,false),(71,false)],[909,921,1362]⟩)))
        (.fork 1
          (.leaf (⟨[(35,false),(44,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1582,1576,1568,1574,1586,1393,1585,1476,1478,1534,1587,1588,1589,1118,900,985]⟩))
          (.leaf (⟨[(8,false),(12,false),(13,false),(34,true),(43,true),(44,false),(51,false),(52,false),(71,false)],[1576,856,184,679]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,false),(33,true),(44,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1590,1582,1576,1534,1544,1586,1393,1476,1478,1589,1000,985,919,902,1591,469,2,461]⟩))
          (.leaf (⟨[(33,true),(44,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1590,1582,1576,1592,1584,1405,1411,1476]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(34,true),(35,true),(43,true),(44,false),(51,false),(52,false),(53,false),(71,false)],[1512,1476,1417]⟩))
          (.leaf (⟨[(44,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1576,1582,1590,1593,1570,1532,1594,1399,1411,1518]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(24,true),(34,true),(35,true),(33,false),(44,true),(51,false),(52,false),(53,false),(62,false)],[1518,1419,1472,1400,1399]⟩))
          (.leaf (⟨[(31,true),(22,false),(26,true),(24,true),(43,true),(35,true),(51,false),(52,false)],[1411,1423,1464]⟩)))
        (.fork 1
          (.leaf (⟨[(14,true),(25,true),(42,false),(23,true),(22,false),(26,true),(32,true),(34,true),(35,true),(33,false)],[937,931,874]⟩))
          (.leaf (⟨[(42,false),(23,true),(22,false),(26,true),(34,true),(33,false),(51,false),(52,false),(62,false),(71,false)],[1566,1568,1464,1598,1356,976,969]⟩)))))

private def steps001 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(25,true),(26,true),(35,true),(33,false),(51,false),(53,false),(62,false),(71,false)],[1356,1258,975]⟩))
          (.leaf (⟨[(8,true),(11,false),(13,false),(25,true),(31,false),(26,true),(34,true),(35,true)],[469,461,2]⟩)))
        (.fork 1
          (.leaf (⟨[(8,false),(42,true),(43,true),(33,false),(51,false),(52,false),(53,false),(71,false)],[1570,856,752,679]⟩))
          (.leaf (⟨[(25,true),(8,true),(31,false),(26,true),(32,true),(35,true),(33,false),(44,true),(51,false),(53,false),(62,false),(71,false)],[1570,1600,1177,937,1601]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(6,true),(3,false),(4,false),(8,true),(31,false),(22,false),(35,true),(33,false)],[872,6,249]⟩))
          (.leaf (⟨[(24,true),(43,true),(33,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1566,1570,1568,1595,1596,1417,1597,1370,1599,1602,537,437,429,368,1604,1033,933,1360]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(33,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1566,1570,1568,1595,1605,1512,1514,1510,1417,1421,1603,1599,1602]⟩))
          (.leaf (⟨[(26,true),(42,true),(31,true),(34,true),(35,true),(44,true),(51,false),(53,false),(71,false)],[1411,1421,1514]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1595,1568,1570,1606,1522,1580,1607,1512,1596]⟩))
          (.leaf (⟨[(8,false),(31,false),(43,true),(42,true),(22,false),(26,false),(51,false),(52,false),(71,false)],[1412,856,400,679]⟩)))
        (.fork 1
          (.leaf (⟨[(11,false),(23,false),(6,true),(3,false),(4,false),(8,true),(22,false),(35,true),(53,false),(62,false)],[1086,6,249]⟩))
          (.leaf (⟨[(23,false),(3,false),(4,false),(8,true),(42,true),(22,false),(24,true),(26,false),(35,true),(44,true),(52,false),(53,false),(62,false)],[534,1484,1610,1013,1029,1130]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(35,true),(51,false),(52,false),(53,false),(62,false),(71,false)],[1608,1595,1512,1407,1472,1484,1584,1412,1384,1609,705,449,717,1611,1589,1118,2,1177]⟩))
          (.leaf (⟨[(11,true),(24,true),(42,true),(26,true),(44,true),(51,false),(52,false),(71,false)],[1033,1029,1360]⟩)))
        (.fork 1
          (.leaf (⟨[(3,true),(42,true),(43,true),(35,true),(44,true),(52,false),(53,false),(62,false)],[697,721,860]⟩))
          (.fork 1
            (.leaf (⟨[(12,true),(42,true),(35,true),(33,true),(44,true),(51,false),(52,false),(71,false)],[1201,1197,1360]⟩))
            (.leaf (⟨[(4,true),(34,true),(35,true),(33,true),(44,true),(52,false),(53,false),(62,false)],[707,731,860]⟩))))))

private def steps002 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(43,true),(34,true),(35,true),(44,true),(51,false),(52,false),(62,false)],[1225,1221,1366]⟩))
          (.leaf (⟨[(11,true),(43,true),(26,true),(35,true),(33,true),(44,true),(52,false),(53,false),(62,false)],[1057,957,1364]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(31,false),(34,true),(26,true),(35,true),(33,true),(44,true),(51,false),(52,false),(53,false),(62,false)],[1616,1417,1617,1618,0,6,553,717,862]⟩))
          (.leaf (⟨[(43,false),(4,false),(35,true),(51,false),(52,false),(53,false),(62,false),(71,false)],[1612,1608,1595,842,828,1580,543,697,1615,1466,6,1613]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,true),(35,true),(51,false),(52,false),(53,false),(62,false),(71,false)],[1612,1608,1595,1616,1620,1417,1619,1597,1421,1514]⟩))
          (.leaf (⟨[(31,true),(43,true),(26,true),(35,true),(33,true),(44,true),(51,false),(53,false),(71,false)],[1409,1423,1514]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(22,false),(35,true),(51,false),(52,false),(53,false),(62,false),(71,false)],[1621,1612,1608,1595,1620,1618,1622,1520,1614,1615,6]⟩))
          (.leaf (⟨[(4,true),(32,true),(35,true),(33,true),(44,true),(52,false),(62,false),(71,false)],[707,673,854]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,true),(51,false),(52,false),(53,false),(62,false),(71,false)],[1608,1595,1612,1621,1564,1624,1620,1623,1622,1405,1520]⟩))
          (.leaf (⟨[(43,true),(32,true),(22,true),(34,true),(33,true),(52,false),(62,false),(71,false)],[1395,1381,1510]⟩)))
        (.fork 1
          (.leaf (⟨[(43,false),(4,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1625,1608,1595,1580,828,722,693]⟩))
          (.leaf (⟨[(22,true),(43,true),(51,false),(52,false),(53,false),(62,false),(71,false)],[1625,1574,1608,1595,1395,1626,1442,1514,1421,1393,1528]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(42,false),(22,false),(34,true),(35,false),(44,true),(51,false),(52,false),(53,false)],[1464,1472,1528,1421]⟩))
          (.leaf (⟨[(31,true),(26,true),(34,true),(33,true),(44,true),(52,false),(53,false),(62,false)],[1421,1409,1516]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(4,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1595,1625,1574,1627,1628,1629,1608,1630,1414,1402,702,1587,1613,447,973,6]⟩))
          (.fork 1
            (.leaf (⟨[(4,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1625,1574,1627,1628,1631,1512,1518,534,402,447]⟩))
            (.leaf (⟨[(22,false),(26,false),(4,true),(35,false),(33,true),(44,true),(51,false),(52,false),(53,false),(62,false)],[1574,1484,1629,683,681,860]⟩))))))

private def steps003 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(51,false),(52,false),(53,false),(62,false),(71,false)],[1632,1625,1574,1608,1595,1518,1633,1628,1393,1580]⟩))
          (.leaf (⟨[(51,false),(52,false),(71,false),(53,false),(62,false)],[1595,1608,1625,1574,1632,1634,1630,1528,1540,681,683,860]⟩)))
        (.fork 1
          (.leaf (⟨[(33,true),(43,true),(4,true),(34,true),(52,false),(53,false),(62,false),(71,false)],[1635,683,860,854,741]⟩))
          (.leaf (⟨[(24,false),(31,false),(7,false),(3,true),(43,true),(34,true),(35,false),(62,false),(71,false)],[628,1402,383]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,true),(4,true),(34,true),(35,false),(52,false),(53,false),(62,false),(71,false)],[1635,1636,1566,661,854,782,747,645,1637,413,411,606]⟩))
          (.leaf (⟨[(6,true),(42,true),(31,true),(4,true),(34,true),(35,false),(51,true),(52,false),(53,false),(71,false)],[687,645,780,786,641]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(32,true),(5,true),(42,true),(31,true),(43,false),(4,true),(51,true),(53,false),(71,false)],[479,1375,1486]⟩))
          (.leaf (⟨[(4,true),(34,true),(35,false),(52,false),(53,false),(62,false),(71,false)],[1635,1638,1540,1580,1639,860,854,681,641,1566,1640,1516,450,385]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,false),(4,false),(35,false),(52,false),(53,false),(62,false),(71,false)],[1635,1540,1580,830,722,641]⟩))
          (.leaf (⟨[(42,true),(31,true),(5,true),(43,true),(35,false),(51,true),(52,false),(53,false)],[813,641,780]⟩)))
        (.fork 1
          (.leaf (⟨[(31,true),(5,true),(34,true),(35,false),(52,false),(53,false),(62,false),(71,false)],[1641,1642,1635,1643,840,663,741,1566]⟩))
          (.leaf (⟨[(5,true),(34,true),(35,false),(52,false),(53,false),(62,false),(71,false)],[1641,1635,1644,702,726,747,741,1566]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,true),(35,false),(71,false),(52,false),(53,false),(62,false)],[1641,1642,1645,854,782,818,679]⟩))
          (.leaf (⟨[(5,false),(4,false),(33,true),(34,false),(35,false),(52,false),(62,false),(71,false)],[854,788,834,658,709]⟩)))
        (.fork 1
          (.leaf (⟨[(31,true),(6,true),(4,false),(35,false),(52,false),(53,false),(62,false),(71,false)],[1646,1572,1647,1642,1635,1643,685,840]⟩))
          (.fork 1
            (.leaf (⟨[(31,false),(5,true),(4,false),(34,false),(52,false),(53,false),(62,false),(71,false)],[1635,1544,1552,724,825]⟩))
            (.leaf (⟨[(11,false),(24,false),(8,true),(44,true),(3,true),(6,false),(4,false),(35,false),(62,false)],[954,56,185]⟩))))))

private def steps004 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,false),(8,true),(44,true),(4,false),(35,false),(52,false),(53,false),(62,false),(71,false)],[1635,1642,1646,1572,1647,1649,1643,698,1648,1460,1510,387,530,1650,911,117,1282]⟩))
          (.leaf (⟨[(24,true),(44,true),(32,false),(7,true),(31,true),(5,true),(33,true),(35,false),(51,true),(52,false)],[1409,573,1454]⟩)))
        (.fork 1
          (.leaf (⟨[(44,true),(4,false),(35,false),(52,false),(53,false),(62,false),(71,false)],[1646,1572,1647,1642,1649,1635,1643,840,663,698,1652,1460,1651,387,389,520]⟩))
          (.leaf (⟨[(24,false),(44,false),(3,true),(31,true),(43,true),(4,false),(34,false),(35,false),(62,false)],[1460,526,387]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(35,false),(52,false),(53,false),(62,false),(71,false)],[1646,1572,1635,1642,1647,1649,1643,840,698,663,1653,1654,573,415,1446]⟩))
          (.leaf (⟨[(31,true),(35,false),(52,false),(53,false),(62,false),(71,false)],[1655,1646,1572,1635,647,854,790,788,645,685,709,1548]⟩)))
        (.fork 1
          (.leaf (⟨[(5,false),(42,true),(43,true),(33,true),(34,false),(35,false),(52,false),(53,false),(71,false)],[790,782,677]⟩))
          (.leaf (⟨[(35,false),(52,false),(53,false),(62,false),(71,false)],[1635,1646,1572,1655,1656,1540,1544,1552,1657,649,825,813,792]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(5,true),(31,false),(52,false),(53,false),(62,false),(71,false)],[1658,1635,1572,1544,1552,765,1537,772,792,1542,721]⟩))
          (.leaf (⟨[(33,true),(43,true),(5,true),(31,false),(52,false),(53,false),(62,false),(71,false)],[1659,1658,1635,765,741,1636,668,840,1525]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(2,true),(24,true),(3,false),(4,false),(42,false),(32,true),(5,true),(51,true)],[87,915,162]⟩))
          (.leaf (⟨[(24,true),(3,false),(44,true),(33,false),(43,true),(34,true),(5,true),(52,false),(53,false),(62,false),(71,false)],[1566,1635,661,1525,840,747,1658,1431,1443,630,1661,958,1116,1225]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,true),(43,true),(5,true),(31,false),(52,false),(53,false),(62,false),(71,false)],[1660,1566,1659,1635,661,1525,840,747,700,1658,717,1662,1516,376,1419]⟩))
          (.leaf (⟨[(24,false),(3,true),(44,false),(6,false),(7,true),(4,false),(42,false),(35,true),(71,false)],[1502,538,471]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(5,true),(31,false),(52,false),(53,false),(62,false),(71,false)],[1659,1658,1635,1660,1566,1525,661,840,747,1663,690,1664,411,1431,550]⟩))
          (.fork 1
            (.leaf (⟨[(5,true),(31,false),(52,false),(53,false),(62,false),(71,false)],[1658,1635,1659,1665,1542,1554,1580,1537,649,741,832]⟩))
            (.leaf (⟨[(43,false),(31,false),(52,false),(53,false),(62,false),(71,false)],[1666,1635,1542,1580,830,652,643]⟩))))))

private def steps005 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(7,true),(44,true),(33,true),(32,false),(34,true),(5,false),(31,false),(35,true)],[1407,441,360]⟩))
          (.leaf (⟨[(42,true),(34,true),(31,false),(52,false),(53,false),(62,false),(71,false)],[1667,1666,854,1658,1635,1525,679,1566,1546,774,1668,1516,1510,1425]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(44,true),(34,true),(31,false),(52,false),(53,false),(62,false),(71,false)],[1667,1666,1669,818,1636,854,1635,1530,747,1658,771,1516,1510,1419,1400,1598,1358,348,1083]⟩))
          (.leaf (⟨[(24,true),(3,true),(32,true),(5,false),(35,true),(51,true),(52,false),(71,false)],[411,1443,614]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,true),(31,false),(52,false),(53,false),(62,false),(71,false)],[1667,1666,854,1658,1635,1669,1530,818,771,747,1636,688,1671,1516,1510,1670,391,1408,1598,1330,348,1083]⟩))
          (.leaf (⟨[(31,false),(52,false),(53,false),(62,false),(71,false)],[1658,1666,854,1672,1572,1544,658,707]⟩)))
        (.fork 1
          (.leaf (⟨[(5,false),(44,true),(34,false),(52,false),(53,false),(62,false),(71,false)],[1572,1658,854,778,707,697,818]⟩))
          (.leaf (⟨[(44,true),(34,false),(52,false),(53,false),(62,false),(71,false)],[1572,1673,1658,1635,1674,647,765,828,776,721,641,840]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,true),(22,true),(26,true),(42,false),(43,true),(8,false),(4,false),(33,true),(31,true)],[1071,1189,300]⟩))
          (.leaf (⟨[(5,true),(34,false),(52,false),(53,false),(62,false),(71,false)],[1675,1572,1673,1658,1635,647,765,828,832,718,663,813,685,1664,573,415,1452,1496,630,1676,1296,1110,35]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(43,true),(8,true),(4,true),(3,true),(33,true),(52,false),(53,false),(62,false)],[457,561,1516]⟩))
          (.leaf (⟨[(34,false),(52,false),(53,false),(62,false),(71,false)],[1673,1635,1572,1675,1677,854,778,834,645,784,1550,1678,1452,614,387]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,true),(33,true),(5,false),(52,false),(53,false),(62,false),(71,false)],[854,1679,1673,1658,1636,707,1580,838,687]⟩))
          (.leaf (⟨[(33,true),(5,false),(52,false),(53,false),(62,false),(71,false)],[854,1679,1673,1658,1635,1680,834,818,830,709,1525,697,772]⟩)))
        (.fork 1
          (.leaf (⟨[(5,false),(52,false),(53,false),(62,false),(71,false)],[1673,1658,1635,854,1681,1566,645,834,818,1537]⟩))
          (.fork 1
            (.leaf (⟨[(42,false),(4,false),(32,true),(52,false),(53,false),(62,false),(71,false)],[1682,1673,1580,840,663]⟩))
            (.leaf (⟨[(4,false),(32,true),(52,false),(53,false),(62,false),(71,false)],[1682,1679,1673,1635,1683,1525,651,842]⟩))))))

private def steps006 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,false),(22,true),(23,true),(43,false),(44,false),(52,false),(53,false),(62,false)],[1580,1364,1342,987]⟩))
          (.leaf (⟨[(33,false),(52,false),(53,false),(62,false),(71,false)],[1682,1679,1673,1658,1635,1566,1684,673,661,645,1580,1640,860,641,1516,1510,1498,385,1685,71,1191,18]⟩)))
        (.fork 1
          (.leaf (⟨[(52,false),(53,false),(71,false),(62,false)],[1635,1658,1673,1679,1682,1686,647,765,741,1684,772,840,641]⟩))
          (.leaf (⟨[(24,false),(33,false),(7,false),(43,false),(51,false),(8,false),(35,true),(32,false),(53,false),(62,false),(71,false)],[1687,1440,1514,1498,1600,995,1125,318]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,true),(34,true),(32,false),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1687,789,668,1521,748,653,842,687,743,1688,1411,1399,560]⟩))
          (.leaf (⟨[(24,true),(8,false),(3,true),(6,true),(31,true),(34,true),(42,true),(4,false),(71,false)],[377,1399,556]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(3,true),(51,false),(35,false),(34,true),(32,false),(5,true),(53,false),(62,false),(71,false)],[1514,1434,427]⟩))
          (.leaf (⟨[(14,true),(26,true),(23,true),(8,true),(25,false),(24,true),(7,false),(42,true),(4,false),(5,true)],[985,117,68]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(7,false),(31,true),(33,false),(34,true),(32,false),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1687,1521,1689,858,774,815,1691,377,1399,1690,1486,558,1692,1264,1334,1041]⟩))
          (.leaf (⟨[(31,true),(33,false),(34,true),(32,false),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1689,1687,1521,1693,687,770,820,733]⟩)))
        (.fork 1
          (.leaf (⟨[(31,false),(35,false),(32,false),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1687,1542,702,815]⟩))
          (.leaf (⟨[(34,true),(32,false),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1687,1689,1695,1521,1694,743,858,770,820,733]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(33,true),(35,true),(43,false),(7,true),(44,true),(3,false),(51,true),(34,false),(52,true)],[569,1407,382]⟩))
          (.leaf (⟨[(33,true),(35,true),(43,false),(44,true),(3,false),(34,false),(32,false),(42,true),(53,false),(62,false),(71,false)],[774,1564,1687,1697,1498,1465,1405,1452]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(2,false),(23,false),(22,true),(26,true),(24,false),(3,false),(31,true),(62,false)],[1096,12,905]⟩))
          (.fork 1
            (.leaf (⟨[(24,false),(33,false),(43,false),(7,true),(6,true),(44,true),(3,false),(31,true),(51,true),(34,false),(32,false),(42,true),(52,true),(53,false),(62,false)],[1440,1394,1481,529,1699,1329,325,1104]⟩))
            (.leaf (⟨[(31,true),(32,false),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1696,1564,1687,641,718,798,774,825,815,728,1698,1700,569,1411,466]⟩))))))

private def steps007 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(6,false),(43,true),(8,true),(51,true),(4,false),(5,true),(52,true),(62,false)],[597,1467,534]⟩))
          (.leaf (⟨[(14,true),(3,true),(44,false),(35,true),(43,true),(31,false),(51,true),(34,false),(42,true),(5,true)],[1317,227,1236]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1687,1696,1564,1701,724,1542,1695,765,825,815,694,1702,1440,372,439,473,1703,1010,912,35]⟩))
          (.leaf (⟨[(43,true),(51,true),(31,false),(34,false),(32,true),(42,true),(4,false),(5,true),(52,true),(62,false),(71,false)],[724,815,1527,702,1702,1456,372,433]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(51,true),(31,false),(34,false),(32,true),(42,true),(4,false),(5,true),(52,true),(62,false),(71,false)],[724,825,718,1705,1554,765,737,726]⟩))
          (.leaf (⟨[(24,false),(3,true),(7,false),(51,false),(32,true),(53,false),(62,false),(71,false)],[1687,1514,628,423]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(33,true),(31,false),(34,false),(32,true),(4,false),(5,true),(52,true)],[1429,409,384]⟩))
          (.leaf (⟨[(14,false),(23,false),(26,false),(35,true),(6,true),(8,true),(34,false),(53,false),(62,false),(71,false)],[1098,1282,249]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,false),(34,false),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1704,1687,724,1706,1570,1527,842,745,726,1708,1514,1498,1707,1455,1373,718,1709,1177,229,180]⟩))
          (.leaf (⟨[(34,false),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1704,1687,1710,651,842,798,653]⟩)))
        (.fork 1
          (.leaf (⟨[(31,true),(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1711,1704,1687,1521,651,858,842,663]⟩))
          (.leaf (⟨[(6,false),(31,false),(34,true),(32,true),(42,true),(4,false),(5,true),(52,true),(62,false),(71,false)],[702,842,789,1527,700]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,false),(34,true),(71,false),(32,true),(42,true),(4,false),(5,true),(52,true),(62,false)],[1713,815,743,1554]⟩))
          (.leaf (⟨[(42,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1687,1704,1711,1712,1714]⟩)))
        (.fork 1
          (.leaf (⟨[(6,true),(31,false),(34,true),(32,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1715,840,1687,743,747,1554,1532,700,837]⟩))
          (.fork 1
            (.leaf (⟨[(31,false),(34,true),(32,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1715,840,1687,1716,702,789,816,700,741]⟩))
            (.leaf (⟨[(34,true),(32,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1715,840,1717,663,1578,842,747]⟩))))))

private def steps008 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,true),(44,true),(8,false),(6,true),(31,true),(32,true),(7,true),(42,false),(4,false),(52,true)],[1179,325,300]⟩))
          (.leaf (⟨[(25,false),(14,false),(44,true),(33,false),(31,true),(34,false),(53,false),(62,false),(71,false)],[1258,1462,1114,903]⟩)))
        (.fork 1
          (.leaf (⟨[(32,true),(4,false),(5,true),(53,false),(62,false),(71,false)],[1715,840,1687,1718,1552,663,1562,1578,842,795,745,1560,1719,1720,571,1377,520]⟩))
          (.leaf (⟨[(14,false),(8,false),(33,false),(43,false),(6,true),(34,false),(4,false),(5,true),(53,false),(62,false),(71,false)],[1721,1550,1564,1715,1530,840,1687,1720,571,575,579,520,554,1699,389]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,true),(13,true),(14,true),(8,false),(6,true),(51,true),(42,false),(52,true),(62,false)],[571,995,520]⟩))
          (.leaf (⟨[(8,false),(33,false),(43,false),(6,true),(34,false),(4,false),(5,true),(53,false),(62,false),(71,false)],[1721,1550,1564,1715,1530,840,1687,1722,325,296,1182,1723,1452,1134,903]⟩)))
        (.fork 1
          (.leaf (⟨[(14,true),(8,true),(33,false),(6,true),(51,true),(34,false),(7,true),(52,true),(71,false)],[325,339,1304]⟩))
          (.leaf (⟨[(33,false),(43,false),(6,true),(34,false),(4,false),(5,true),(53,false),(62,false),(71,false)],[1721,1550,1564,1715,1530,840,1687,1724,1725,1264,1322,1720,189,571,565,382]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,false),(6,true),(34,false),(4,false),(5,true),(53,false),(62,false),(71,false)],[1721,1564,1715,1530,840,1687,1562,1550,1726,765,737,1697,1498,1500,1371,369,1699,1269,325,300]⟩))
          (.leaf (⟨[(14,true),(8,false),(44,true),(43,true),(6,true),(7,true),(42,false),(4,false),(52,true)],[1341,325,300]⟩)))
        (.fork 1
          (.leaf (⟨[(6,true),(34,false),(4,false),(5,true),(53,false),(62,false),(71,false)],[1715,1721,1530,840,1687,1727,653,685,718,698,837,1728,1264,1258,1720,1239,575,891,944]⟩))
          (.leaf (⟨[(34,false),(4,false),(5,true),(53,false),(62,false),(71,false)],[1715,1721,1530,1687,1729,842,798,653]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(6,false),(4,false),(5,true),(53,false),(62,false),(71,false)],[1715,1721,1530,1687,842,750,653]⟩))
          (.leaf (⟨[(43,true),(33,false),(6,true),(34,true),(32,false),(7,true),(42,false),(4,false),(52,true),(53,false),(62,false)],[1530,1538,733,704,1728,1264,1322,1233]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(14,false),(43,false),(33,false),(31,true),(32,false),(53,false),(62,false),(71,false)],[1258,1264,1440,1498,905]⟩))
          (.fork 1
            (.leaf (⟨[(14,false),(43,false),(3,false),(35,true),(51,true),(8,false),(33,false),(32,false),(7,true),(42,false),(53,false),(62,false),(71,false)],[1530,1687,1264,1733,569,520,10,897]⟩))
            (.leaf (⟨[(4,false),(5,true),(53,false),(62,false),(71,false)],[1687,1715,840,1721,1530,1730,1731,743,1538,733,816,704,739,1732,1734,1293,325,300]⟩))))))

private def steps009 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,false),(42,false),(33,false),(34,false),(43,false),(6,true),(5,true),(52,true)],[1184,1186,323]⟩))
          (.leaf (⟨[(14,false),(32,false),(43,false),(6,true),(5,true),(53,false),(62,false),(71,false)],[1542,1735,1687,659,1564,647,1550,1720,1733,575]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(43,false),(6,true),(5,true),(53,false),(62,false),(71,false)],[1735,1687,1542,659,1564,647,1737,265,1186,1736,269]⟩))
          (.leaf (⟨[(33,false),(34,false),(32,true),(43,false),(6,true),(4,true),(53,false),(62,false),(71,false)],[1570,1554,645]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(43,false),(6,true),(5,true),(53,false),(62,false),(71,false)],[1738,1735,1687,1739,745,649,850,1578,1562,765]⟩))
          (.leaf (⟨[(43,false),(6,true),(5,true),(53,false),(62,false),(71,false)],[1735,1687,1740,659,743,1554]⟩)))
        (.fork 1
          (.leaf (⟨[(34,true),(42,false),(43,true),(4,true),(5,true),(52,true),(53,false),(62,false)],[659,661,1530]⟩))
          (.leaf (⟨[(24,true),(12,false),(14,true),(7,false),(3,false),(33,true),(32,true),(52,true)],[1429,913,30]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,false),(44,false),(51,false),(4,true),(5,true),(52,true),(53,false),(71,false)],[1514,1476,491]⟩))
          (.leaf (⟨[(14,true),(24,true),(7,false),(3,false),(31,true),(33,true),(32,true),(43,true),(52,true)],[1157,1743]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(6,true),(5,true),(53,false),(62,false),(71,false)],[1687,1735,1741,811,815,1742,1564,1570,745,655,1552,1744,1429,373,1745,1328,1356,1299,462]⟩))
          (.leaf (⟨[(14,false),(35,false),(34,false),(42,false),(4,true),(5,true),(52,true),(53,false),(62,false)],[1294,1322,275]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(6,true),(5,true),(53,false),(62,false),(71,false)],[1735,1687,1741,811,815,1742,1564,1570,655,745,1746,707,1747,1341,277,258]⟩))
          (.leaf (⟨[(44,true),(14,true),(43,true),(6,false),(4,true),(5,true),(52,true),(62,false),(71,false)],[277,837,1341,352,356,269,273,1344]⟩)))
        (.fork 1
          (.leaf (⟨[(42,false),(44,false),(16,false),(14,true),(6,false),(4,true),(52,true),(62,false),(71,false)],[846,1344,273]⟩))
          (.fork 1
            (.leaf (⟨[(14,true),(33,true),(43,true),(5,true),(53,false),(62,false),(71,false)],[1748,1735,1687,277,1749,1750,649,1319,750,1278,1362,352,653,737,705,804,1230,1637,883,481,1386]⟩))
            (.leaf (⟨[(42,true),(44,false),(14,false),(33,true),(43,true),(6,false),(4,true),(5,true),(52,true),(53,false),(62,false)],[649,750,653,1168,163,1266,336,705]⟩))))))

private def steps010 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(33,true),(43,true),(5,true),(53,false),(62,false),(71,false)],[1751,1748,1735,1687,1752,1742,846,1322,798,1282,173]⟩))
          (.leaf (⟨[(42,false),(15,true),(44,true),(14,false),(33,true),(43,true),(4,true),(5,true),(52,true),(53,false),(62,false)],[1742,1322,1747,1211]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(51,true),(12,false),(13,false),(32,false),(42,true),(4,true),(5,true)],[479,481,870]⟩))
          (.leaf (⟨[(33,true),(43,true),(5,true),(53,false),(62,false),(71,false)],[1748,1735,1687,1751,1753,837,336,1754,649,750,677,167,163,858,792,1755,638,600,1425]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(33,false),(43,true),(6,false),(4,true),(5,true),(53,false),(71,false)],[800,768,661]⟩))
          (.leaf (⟨[(32,true),(43,true),(6,false),(4,true),(5,true),(52,true),(62,false),(71,false)],[661,655,798]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(14,false),(3,true),(32,false),(8,true),(33,false),(53,false),(62,false)],[1258,1440,1090,39]⟩))
          (.leaf (⟨[(24,true),(51,true),(31,false),(42,true),(8,true),(33,false),(4,true),(5,true),(62,false)],[479,537,1400]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,true),(5,true),(53,false),(62,false),(71,false)],[1748,1735,1687,1756,1757,837,1758,750,1538,653,1534,813,1760,802,1759,1703,729]⟩))
          (.leaf (⟨[(24,false),(8,true),(33,false),(34,false),(3,true),(31,true),(32,false),(43,false),(53,false)],[1440,1394,401]⟩)))
        (.fork 1
          (.leaf (⟨[(14,true),(25,true),(24,true),(35,true),(8,true),(42,false),(33,false),(51,true),(43,false),(5,true)],[229,1077,1180]⟩))
          (.leaf (⟨[(32,false),(5,true),(53,false),(62,false),(71,false)],[1761,1748,1735,1687,1542,750,659,1564,647,641,768,1556,1762,479,1496,1763,1258,1334,193]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(32,true),(43,false),(6,false),(4,true),(5,true),(52,true),(62,false),(71,false)],[1554,659,1560,800,675]⟩))
          (.leaf (⟨[(24,true),(3,true),(51,true),(42,false),(33,true),(32,true),(43,false),(6,false),(52,true)],[411,1429,510]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(3,true),(5,true),(53,false),(62,false),(71,false)],[1687,1735,1748,1761,1764,1765,649,1578,737,1766,508,848,844,1334,1090,73]⟩))
          (.fork 1
            (.leaf (⟨[(3,true),(5,true),(53,false),(62,false),(71,false)],[1761,1735,1764,1687,1748,1765,649,1578,737,848,1767,203,285,1348]⟩))
            (.leaf (⟨[(14,true),(44,true),(34,true),(35,false),(31,false),(42,false),(33,true),(4,true),(5,true),(52,true)],[285,1247,1214]⟩))))))

private def steps011 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,false),(17,true),(13,true),(7,false),(3,false),(35,false),(42,false),(43,false),(6,false),(4,true)],[458,508,79]⟩))
          (.leaf (⟨[(5,true),(53,false),(62,false),(71,false)],[1687,1735,1748,1761,1764,1765,649,1578,844,647,765,1552,1768,741,690,1769,1334,267,1348,1770,1429,409,386]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(44,true),(42,false),(6,false),(14,false),(43,false),(53,false),(71,false)],[844,1334,510,1114,73]⟩))
          (.leaf (⟨[(42,false),(51,true),(6,false),(14,false),(3,false),(43,false),(53,false),(62,false),(71,false)],[1771,330,1334,754,778,844,826,1772,1425,482,582,77]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(2,true),(8,true),(7,false),(42,true),(51,true),(17,true),(13,true),(4,true),(43,false),(5,false)],[475,77,494]⟩))
          (.leaf (⟨[(51,true),(6,false),(14,false),(3,false),(43,false),(53,false),(62,false),(71,false)],[1771,330,1334,754,778,830,1687,1773,809,1209,1521,734,1774,386,430,1425]⟩)))
        (.fork 1
          (.leaf (⟨[(6,false),(14,false),(3,false),(43,false),(53,false),(62,false),(71,false)],[1771,754,778,830,1775,858,1578,681]⟩))
          (.leaf (⟨[(2,false),(12,false),(14,false),(34,true),(3,false),(5,false),(52,true),(53,false),(62,false)],[754,586,12,1427]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(3,false),(43,false),(53,false),(62,false),(71,false)],[1771,754,778,830,1687,1334,1776,169,222,220,307,1578,1777,571,79,1506]⟩))
          (.leaf (⟨[(3,false),(43,false),(53,false),(62,false),(71,false)],[1771,830,1687,778,754,1778,1247,1346,273,852,774,838,265,1153,1177,334,1770,1429,1101,1506]⟩)))
        (.fork 1
          (.leaf (⟨[(15,false),(6,false),(14,true),(43,false),(53,false),(62,false),(71,false)],[1779,1771,830,1687,1346,334,273,155,191,786]⟩))
          (.leaf (⟨[(25,false),(12,false),(51,false),(32,true),(13,false),(34,false),(3,true),(4,true),(62,false),(71,false)],[1508,894,367]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,true),(33,true),(6,false),(14,true),(43,false),(53,false),(62,false),(71,false)],[1771,830,1779,1780,167,1687,1247,245,784,844,643,163,858,1781,513,1125,598]⟩))
          (.leaf (⟨[(32,true),(31,true),(17,false),(33,true),(15,true),(14,true),(43,false),(52,true),(62,false)],[1249,1155,1354]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(8,true),(31,true),(6,false),(43,false),(53,false),(62,false),(71,false)],[1779,1771,598,1498,401]⟩))
          (.fork 1
            (.leaf (⟨[(33,true),(6,false),(14,true),(43,false),(53,false),(62,false),(71,false)],[1780,1779,1771,830,1687,1247,167,1782,1228,1232,1783,784,1296,705,1784,379,1081,1474]⟩))
            (.leaf (⟨[(34,false),(6,false),(14,true),(43,false),(53,false),(62,false),(71,false)],[1785,1554,1780,1779,1687,1560,800,1784,1079,442,1462,399]⟩))))))

private def steps012 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(6,false),(14,true),(43,false),(53,false),(62,false),(71,false)],[1771,1785,766,1687,1786,1293,1554,1163,1780,1784,1079,610,1060,393]⟩))
          (.leaf (⟨[(6,false),(14,true),(43,false),(53,false),(62,false),(71,false)],[1771,830,1687,1785,1554,766,1786,1163,1293,1787,760,318,657]⟩)))
        (.fork 1
          (.leaf (⟨[(15,true),(8,false),(6,true),(14,true),(3,true),(53,false),(62,false),(71,false)],[1771,1687,325,201,852,784,739]⟩))
          (.leaf (⟨[(13,true),(6,true),(14,true),(4,true),(53,false),(62,false),(71,false)],[1771,1687,273,265,852]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,true),(34,false),(44,true),(35,true),(8,true),(15,true),(6,true),(14,true),(3,true),(4,true),(43,false),(52,true),(53,false),(62,false)],[707,201,711,1762,539,1079,1506]⟩))
          (.leaf (⟨[(14,true),(43,false),(53,false),(62,false),(71,false)],[1779,1771,830,1687,1788,1790,1346,325,201,1789,852,786,838,739,1791,662]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(6,true),(43,false),(53,false),(62,false),(71,false)],[1792,1779,1771,830,1687,852,838,342,739,303,187,1302]⟩))
          (.leaf (⟨[(51,false),(6,true),(43,false),(53,false),(62,false),(71,false)],[1793,1792,1334,1578,1356,295]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(6,true),(43,false),(53,false),(62,false),(71,false)],[1792,1779,1771,830,1687,1793,1794,739,737,1560,1282,1739,187,1264]⟩))
          (.leaf (⟨[(24,true),(34,false),(8,true),(33,true),(35,false),(3,true),(4,true),(43,false)],[379,457,1416]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(8,true),(33,true),(32,true),(35,false),(3,true),(4,true),(43,false),(5,false),(52,true),(53,false),(62,false)],[1796,1460,586,423]⟩))
          (.leaf (⟨[(43,false),(53,false),(62,false),(71,false)],[1771,1687,830,1779,1792,1334,1795,330,191,762,766,167,328,1797,179,1356,1342,643,1766,1772,1498,391]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,false),(51,true),(7,false),(8,false),(33,true),(34,true),(6,false),(53,false),(62,false)],[638,600,1425]⟩))
          (.leaf (⟨[(4,true),(33,true),(34,true),(3,true),(6,false),(14,false),(53,false),(62,false),(71,false)],[1771,330,1798,1687,655,762,729,1233,336,340,1322,1181,233,852,1799,1395,1427,870]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(8,true),(4,false),(33,true),(34,true),(3,true),(43,true),(5,false),(53,false)],[1395,457,502]⟩))
          (.fork 1
            (.leaf (⟨[(33,true),(34,true),(3,true),(6,false),(14,false),(53,false),(62,false),(71,false)],[1771,330,1798,1687,1800,818,1527,762,1233,156,280,1801,598,586,37]⟩))
            (.leaf (⟨[(34,true),(3,true),(6,false),(14,false),(53,false),(62,false),(71,false)],[1771,330,1798,1687,1802,766,1258,1233,1221,1322,1326,286,1525,1759,257,263,1471,404,106,35]⟩))))))

private def steps013 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,false),(22,false),(12,true),(3,true),(17,true),(14,false),(5,false),(53,false)],[40,1006,37]⟩))
          (.leaf (⟨[(22,false),(8,true),(35,true),(12,true),(3,true),(17,true),(14,false),(43,true),(5,false),(52,true),(53,false)],[1804,1159,191,189,360,46,35]⟩)))
        (.fork 1
          (.leaf (⟨[(33,false),(3,true),(6,false),(14,false),(53,false),(62,false),(71,false)],[1803,1282,1771,330,1798,1687,766,800,1570,1805,1467,1456,586,37]⟩))
          (.leaf (⟨[(24,false),(12,true),(3,true),(17,true),(6,false),(5,false),(53,false),(62,false)],[598,586,37]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(3,true),(6,false),(14,false),(53,false),(62,false),(71,false)],[1771,330,1798,1687,1803,1282,1806,1807,961,594,1471,818,826,187]⟩))
          (.leaf (⟨[(6,false),(14,false),(53,false),(62,false),(71,false)],[1798,1771,1687,330,1808,778,754,750,1527,818,826,270,1221,220,1777,313,549,79,1126]⟩)))
        (.fork 1
          (.leaf (⟨[(3,false),(14,false),(53,false),(62,false),(71,false)],[1809,1798,1771,1687,778,754,683,818,1527,666,774,154,685,293,295,668,670,1356,307,1668,1096,1136,1425]⟩))
          (.leaf (⟨[(34,true),(14,false),(53,false),(62,false),(71,false)],[1810,1809,1798,1771,1687,739,679,1356,818,1322,179]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,true),(14,false),(53,false),(62,false),(71,false)],[1811,1810,1809,1798,1687,655,811,1564]⟩))
          (.leaf (⟨[(14,false),(53,false),(62,false),(71,false)],[1798,1771,1687,1809,1810,1811,1282,1812,818,161,282,1804,280,543,251,1456,1570,1467]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(3,true),(6,true),(53,false),(62,false),(71,false)],[1813,1771,1687,197,209,852]⟩))
          (.leaf (⟨[(15,true),(6,true),(53,false),(62,false),(71,false)],[1813,1798,1771,1687,325,1319,852,818,811]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(3,true),(6,true),(53,false),(62,false),(71,false)],[1815,1798,1771,1687,1814,1254,1302,655,679,818]⟩))
          (.leaf (⟨[(6,true),(53,false),(62,false),(71,false)],[1798,1771,1687,1815,1816,778,754,683,818,1527,666,774,1254,1221,685,239,670,1362,1668,586,1142,571]⟩)))
        (.fork 1
          (.leaf (⟨[(17,true),(34,true),(6,false),(14,true),(43,true),(5,false),(52,true),(53,false),(62,false)],[1341,1293,826,762,766,1527]⟩))
          (.fork 1
            (.leaf (⟨[(34,true),(6,false),(62,false),(14,true),(43,true),(5,false),(52,true),(53,false)],[1818,334,1319,1247,818,826,754,655,717,760]⟩))
            (.leaf (⟨[(24,true),(51,true),(17,false),(15,true),(14,true),(43,true),(52,true),(71,false)],[1315,1079,1467,1060]⟩))))))

private def steps014 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(15,true),(53,false),(62,false),(71,false)],[1817,1687,1771,1798,1813,1819,798,1319,818,826,1552,655,1341,1157,762,1564,1523,1315,1820,1456,882,403]⟩))
          (.leaf (⟨[(53,false),(62,false),(71,false)],[1687,1771,1798,1813,1817,1819,798,1821,334,1302,1341,1807,209,826,1471,852,594,1101]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(33,false),(51,true),(31,false),(17,true),(43,true),(15,false),(52,true),(53,true)],[1089,1467,872]⟩))
          (.leaf (⟨[(6,false),(14,true),(44,false),(13,false),(15,false),(34,false),(62,false),(71,false)],[1302,1822,798,304,221]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(51,true),(6,true),(16,false),(35,true),(13,false),(43,true),(52,true),(34,false),(53,true)],[757,811,178]⟩))
          (.leaf (⟨[(24,false),(33,false),(3,false),(5,false),(35,true),(14,true),(12,true),(34,false),(71,false)],[1456,414,943]⟩)))
        (.fork 1
          (.leaf (⟨[(14,true),(44,false),(13,false),(43,true),(15,false),(52,true),(34,false),(62,false),(71,false)],[1302,1822,1157,1552,1206,1285,1824,815,1825,852,1250,781,1527,1826,1471,509,406]⟩))
          (.leaf (⟨[(44,false),(17,true),(43,true),(15,false),(52,true),(34,false),(62,false),(71,false)],[1822,1333,1302,1827,1326,1257,1558,1210,1529,1285,1823,1825,1456,1132,798,304,39]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,false),(33,false),(5,false),(3,true),(14,false),(17,true),(12,true),(15,false),(34,false),(71,false)],[1456,90,37]⟩))
          (.leaf (⟨[(6,false),(14,false),(44,true),(13,false),(17,true),(15,false),(34,false),(62,false),(71,false)],[1302,1822,798,223,187,328,266,753,1829,1089,1477,58]⟩)))
        (.fork 1
          (.leaf (⟨[(3,true),(14,false),(44,true),(13,false),(17,true),(15,false),(34,false),(62,false),(71,false)],[1830,1302,1822,223,187,328,266,251,1829,1089,1477,46]⟩))
          (.leaf (⟨[(33,false),(3,false),(44,true),(13,false),(15,false),(52,true),(62,false),(71,false)],[1822,796,166,833]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(16,true),(8,false),(3,false),(14,false),(17,true),(15,false),(34,false),(53,true),(62,false)],[468,1098,1129]⟩))
          (.leaf (⟨[(17,true),(43,true),(15,false),(52,true),(34,false),(62,false),(71,false)],[1302,1822,1333,1828,1341,1830,1831,1832,1257,251,1197,1356,328,296,1833,1117,503,976]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(44,true),(31,true),(13,false),(33,true),(17,false),(43,true),(52,true),(53,true),(62,false)],[1409,1485,1036]⟩))
          (.fork 1
            (.leaf (⟨[(3,false),(23,true),(26,false),(44,true),(35,false),(13,false),(17,false),(34,false),(53,true),(71,false)],[190,466,499]⟩))
            (.leaf (⟨[(14,false),(43,true),(15,false),(52,true),(34,false),(62,false),(71,false)],[1834,1304,1302,1822,1288,1159,1527,1228,1541,1523,1326,1835,1040,1038,1098,1836,377,415,330]⟩))))))

private def steps015 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(16,false),(32,false),(14,true),(33,true),(12,true),(15,false),(34,false),(71,false)],[1138,1444,919]⟩))
          (.leaf (⟨[(3,true),(51,true),(14,true),(17,false),(12,true),(15,false),(52,true),(71,false)],[197,209,354]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(15,false),(52,true),(34,false),(62,false),(71,false)],[1302,1834,1304,1837,1157,1552,1228,1527,1181,1564,1308,1236,1838,1009,907,1839,798,364,271]⟩))
          (.leaf (⟨[(17,false),(14,true),(15,false),(52,true),(34,false),(62,false),(71,false)],[1840,1346,1302,1304,1348,1153,1564,1151,1241,1238,1352,1838,1009,907,1380]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(14,true),(43,false),(12,true),(34,false),(62,false),(71,false)],[1822,1554,1560,1169]⟩))
          (.leaf (⟨[(14,true),(15,false),(52,true),(34,false),(62,false),(71,false)],[1840,1346,1302,1822,1841,1842,1257,1564,1153,1173,1552]⟩)))
        (.fork 1
          (.leaf (⟨[(3,false),(33,true),(31,false),(17,true),(43,false),(12,true),(34,false),(62,false),(71,false)],[798,712,251]⟩))
          (.leaf (⟨[(26,true),(5,false),(6,false),(32,true),(16,true),(17,true),(12,true),(15,false),(52,true),(53,true)],[1131,939,94]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(51,false),(17,true),(15,false),(52,true),(34,false),(62,false),(71,false)],[1843,1840,1346,1302,1822,1356,1564,1337,1285,1161,1560,1562,1844,161,223,842,1845,594,328,1412,501]⟩))
          (.leaf (⟨[(3,true),(44,true),(17,true),(14,false),(13,true),(12,true),(15,false),(53,true),(62,false)],[223,185,328]⟩)))
        (.fork 1
          (.leaf (⟨[(26,false),(5,true),(7,true),(33,false),(51,true),(34,false),(62,false),(71,false)],[1456,1462,573]⟩))
          (.leaf (⟨[(17,true),(15,false),(52,true),(34,false),(62,false),(71,false)],[1843,1840,1346,1302,1822,1846,1257,1321,1554,1560,1173,1337,1847,212,214,1848,903,623,1014]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(3,false),(31,false),(32,true),(33,true),(43,false),(34,false),(62,false),(71,false)],[1822,798,712,769]⟩))
          (.leaf (⟨[(15,false),(52,true),(34,false),(62,false),(71,false)],[1302,1840,1346,1843,1849,1304,1348,1288,1147,1356,1161,1850,161,211,330]⟩)))
        (.fork 1
          (.leaf (⟨[(33,true),(14,false),(3,true),(17,false),(52,true),(34,false),(62,false),(71,false)],[1288,1851,1822,1249,1356,753,737,340,262,199]⟩))
          (.fork 1
            (.leaf (⟨[(13,true),(51,true),(12,true),(33,false),(32,true),(15,true),(52,true),(34,false),(53,true),(62,false)],[1325,1159,1560]⟩))
            (.leaf (⟨[(26,true),(44,true),(4,false),(42,true),(43,true),(5,false),(14,false),(15,true),(52,true),(53,true)],[1033,1485,46]⟩))))))

private def steps016 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(4,false),(13,false),(12,true),(33,false),(3,true),(17,false),(15,true),(34,false),(71,false)],[1456,78,21]⟩))
          (.leaf (⟨[(12,true),(14,false),(3,true),(17,false),(52,true),(34,false),(62,false),(71,false)],[1852,1310,1288,1851,1822,1285,211,1268,330,1853,1228,1232,1208,171,1855,284,1854]⟩)))
        (.fork 1
          (.leaf (⟨[(13,false),(14,false),(3,true),(17,false),(52,true),(34,false),(62,false),(71,false)],[1856,1852,1310,1288,1851,1822,1222,1228,667,665,310,781,1226,1202,1854,1456,906,1021]⟩))
          (.leaf (⟨[(26,false),(43,true),(31,false),(12,false),(16,true),(33,false),(17,false),(15,true),(34,false),(71,false)],[1456,904,1021]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(3,true),(17,false),(52,true),(34,false),(62,false),(71,false)],[1851,1822,1288,1852,1310,1856,1857,1337,1161,1560,1196,655,1315,284,1262,815,1858,1485,439,476]⟩))
          (.leaf (⟨[(44,false),(12,false),(33,false),(14,true),(17,false),(15,true),(52,true),(34,false),(62,false)],[1560,1196,1319]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(4,true),(7,false),(35,true),(31,true),(42,false),(43,false),(14,true),(15,true),(53,true)],[397,1103,508]⟩))
          (.leaf (⟨[(26,false),(33,false),(14,true),(52,true),(34,false),(62,false),(71,false)],[1851,1456,1462,1079]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(3,true),(17,false),(52,true),(34,false),(62,false),(71,false)],[1859,1851,1822,1310,1862,1127,1117,964,1285,781,1860,24,1343,399,1554]⟩))
          (.leaf (⟨[(43,false),(35,false),(33,true),(14,true),(3,true),(17,false),(15,true),(34,false),(62,false)],[203,1232,1562,167,1153,660]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(44,true),(4,false),(13,true),(51,false),(31,true),(5,false),(33,true),(14,true),(53,true)],[1409,1007,478]⟩))
          (.leaf (⟨[(3,true),(17,false),(52,true),(34,false),(62,false),(71,false)],[1851,1822,1859,1863,1271,203,1864,1319,1552,1157,1523,1202,167,165,822,1865,972,534,1489]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,true),(17,false),(52,true),(34,false),(62,false),(71,false)],[1866,798,1851,1822,337,325,256,796,262,1241,1249,1564]⟩))
          (.leaf (⟨[(33,true),(32,true),(6,true),(3,false),(17,false),(15,true),(52,true),(34,false),(53,true)],[769,1249,256]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(12,false),(35,true),(7,true),(33,false),(32,true),(6,true),(15,true),(52,true),(62,false)],[1549,293,1198]⟩))
          (.fork 1
            (.leaf (⟨[(26,false),(12,false),(7,true),(16,true),(33,false),(3,false),(17,false),(15,true),(34,false),(71,false)],[1456,36,121]⟩))
            (.leaf (⟨[(17,false),(52,true),(34,false),(62,false),(71,false)],[1851,1822,1866,798,1867,1288,1868,1310,796,323,226,1285,1869,1554,1560,1870,1455,1391,1120]⟩))))))

private def steps017 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,true),(12,false),(51,true),(14,false),(6,true),(3,false),(17,true),(15,true)],[135,1107,12]⟩))
          (.leaf (⟨[(12,false),(51,true),(35,false),(14,false),(33,false),(6,true),(3,false),(17,true),(15,true),(34,false),(53,true),(71,false)],[1872,1456,942,1105]⟩)))
        (.fork 1
          (.leaf (⟨[(32,true),(33,false),(3,false),(52,true),(34,false),(62,false),(71,false)],[1871,1851,1822,798,335,796,325,214,1299,758,1873,1853,152,171,718,698,722,1854,1456,438,1105]⟩))
          (.leaf (⟨[(26,false),(32,false),(33,false),(52,true),(34,false),(62,false),(71,false)],[1871,1851,1822,1456,1432,1105]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(3,false),(52,true),(34,false),(62,false),(71,false)],[1871,1851,1822,798,335,796,325,214,1874,1875,135,1117,10]⟩))
          (.leaf (⟨[(43,true),(35,true),(7,true),(16,true),(14,false),(8,true),(5,false),(3,false),(17,true)],[319,1239,152]⟩)))
        (.fork 1
          (.leaf (⟨[(3,false),(52,true),(34,false),(62,false),(71,false)],[1871,1851,1822,798,335,1876,1273,1564,784,1257,339,1872,214,216,970,1075,1073,1460,1877,1164,1504,1211]⟩))
          (.leaf (⟨[(43,false),(16,true),(33,false),(14,false),(7,true),(32,false),(3,true),(34,false),(62,false),(71,false)],[1164,1554,177]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(6,true),(32,false),(52,true),(34,false),(62,false),(71,false)],[1564,1878,1871,1851,1822,335,247,784,786,339,753,1290,1875,135,1879,319,1071,40]⟩))
          (.leaf (⟨[(5,false),(14,false),(32,false),(52,true),(34,false),(62,false),(71,false)],[1880,1564,1878,1851,1822,784,762,753,1261,204]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(16,true),(14,false),(32,false),(52,true),(34,false),(62,false),(71,false)],[1880,1564,1878,1871,1851,1881,333,800,737,804,199,1822,1239,1333,1552,724,1755,634,957,1071,864]⟩))
          (.leaf (⟨[(43,false),(14,false),(32,false),(52,true),(34,false),(62,false),(71,false)],[1880,1871,1851,1564,1881,333,800,1878,1164,842,167]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(32,false),(52,true),(34,false),(62,false),(71,false)],[1880,1564,1878,1871,1851,1822,1881,199,333,800,737,804,1883,1541,1333,1882,1552,724,1755,634,1132,957]⟩))
          (.leaf (⟨[(33,true),(14,true),(32,false),(3,true),(17,true),(15,true),(34,false),(71,false)],[245,203,784]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(32,false),(52,true),(34,false),(62,false),(71,false)],[1851,1871,1878,1884,1885,1564,1875,1101,1125,1458,1822,1319,1541,1552]⟩))
          (.fork 1
            (.leaf (⟨[(32,false),(52,true),(34,false),(62,false),(71,false)],[1878,1871,1851,1822,1564,1880,1884,1885,1875,800,1101,1125,333,351,1458,1886,1554,660,1215,1861]⟩))
            (.leaf (⟨[(14,true),(33,false),(32,true),(3,true),(17,true),(15,true),(34,false),(71,false)],[225,201,800]⟩))))))

private def steps018 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(52,true),(34,false),(62,false),(71,false)],[1851,1871,1878,1887,1822,1273,1888,800,335,247,228,764,1853,286,187,724,728,704,1854,1456,80,879]⟩))
          (.leaf (⟨[(24,true),(42,true),(31,true),(13,false),(4,false),(14,false),(3,true),(17,true),(15,true),(53,true)],[1105,375,42]⟩)))
        (.fork 1
          (.leaf (⟨[(42,true),(31,true),(43,true),(6,true),(52,true),(34,false),(62,false),(71,false)],[1871,1822,1333,1878,1887,655,1851,247,335,1273,1888,1890,1456,1654,1854]⟩))
          (.leaf (⟨[(26,true),(12,true),(31,true),(13,false),(5,false),(6,true),(14,false),(17,true),(15,true)],[135,905,40]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,true),(43,true),(6,true),(52,true),(34,false),(62,false),(71,false)],[1871,1822,1333,1878,1851,247,335,1887,1273,1888,1891,1202,1892,1456,1034,23]⟩))
          (.leaf (⟨[(26,false),(42,true),(31,false),(4,false),(43,true),(35,false),(33,false),(34,false),(71,false)],[726,1456,396,509]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(6,true),(52,true),(34,false),(62,false),(71,false)],[1878,1871,1851,247,1822,335,1887,1273,1888,655,1333,1893,1552,1230,1894,135,1071,40]⟩))
          (.leaf (⟨[(6,true),(52,true),(34,false),(62,false),(71,false)],[1889,1851,1871,1878,1887,1822,1273,1888,335,247,1895,1554,1562,1173,669,1890,1226,1456,1892]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,false),(6,false),(8,true),(33,false),(32,true),(62,false),(71,false)],[1822,1554,842,669]⟩))
          (.leaf (⟨[(52,true),(34,false),(62,false),(71,false)],[1822,1851,1871,1878,1887,1273,1888,1889,1896,1897,655,1333,264,1275,333,706,702,270,1854,1890,1456]⟩)))
        (.fork 1
          (.leaf (⟨[(6,false),(31,true),(17,true),(33,false),(34,false),(62,false),(71,false)],[1898,1566,1822,1173,854,798,800,231,665,1222]⟩))
          (.leaf (⟨[(8,true),(6,true),(31,true),(43,true),(17,true),(32,true),(33,false),(15,true),(52,false),(34,false),(53,true),(71,false)],[335,1173,337,669,272,735,1286,1892,1456,1448,1105]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,true),(43,true),(17,true),(33,false),(15,true),(34,false),(62,false),(71,false)],[1898,1566,1822,1173,1899,335,1900,788,1215,1239,1184]⟩))
          (.leaf (⟨[(6,true),(43,true),(17,true),(33,false),(15,true),(34,false),(62,false),(71,false)],[1901,1552,1898,1566,1822,335,658,291,303,301,1300,340,732,788,163,1275,1826,1105,509,406]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(13,true),(51,false),(43,true),(17,true),(33,false),(15,true),(34,false),(53,true)],[1105,1019,1424]⟩))
          (.fork 1
            (.leaf (⟨[(43,true),(17,true),(33,false),(15,true),(34,false),(62,false),(71,false)],[1898,1566,1822,1901,1552,1902,854,798,800,333,1888,301,1150,1903,1512,372,435]⟩))
            (.leaf (⟨[(24,false),(43,false),(33,false),(34,false),(62,false),(71,false)],[1560,1554,1898,1566,1456,1510,1391]⟩))))))

private def steps019 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,true),(33,false),(15,true),(34,false),(62,false),(71,false)],[1898,1566,1822,1904,1554,1560,1173,1899,1179,303,335,272,276,1905,1105,486,121]⟩))
          (.leaf (⟨[(5,false),(11,true),(24,true),(16,true),(17,false),(33,false),(15,true),(52,false),(62,false),(71,false)],[1566,854,127,796,342,201]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(43,false),(31,true),(33,false),(15,true),(34,false),(62,false),(71,false)],[1905,1560,1906,1310,1898,1822,1907,665,798,796,127]⟩))
          (.leaf (⟨[(43,false),(31,true),(33,false),(15,true),(34,false),(62,false),(71,false)],[1906,1898,1566,1560,1905,1908,1108,1391,917,958]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(22,false),(24,true),(43,true),(31,true),(32,true),(33,false),(34,false)],[1383,1375,1392]⟩))
          (.leaf (⟨[(24,true),(31,true),(33,false),(15,true),(34,false),(62,false),(71,false)],[1906,1898,1310,1566,1909,1167,1292,1822,1021,1910,1108,1120,1907,1019,663,671,310]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(23,true),(26,true),(35,true),(43,true),(31,true),(32,true),(33,false),(62,false),(71,false)],[663,439,796]⟩))
          (.leaf (⟨[(31,true),(33,false),(15,true),(34,false),(62,false),(71,false)],[1906,1310,1898,1566,1822,1909,1167,1292,1911,1456,1510,1423,1385,1912,854,490,291]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,false),(33,false),(15,true),(34,false),(62,false),(71,false)],[1913,1554,1906,1310,1898,854,658,291]⟩))
          (.leaf (⟨[(6,false),(24,false),(33,false),(34,false),(62,false),(71,false)],[1898,1510,1456,1566,798,800,437]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(33,false),(15,true),(34,false),(62,false),(71,false)],[1914,1906,1913,1204,1552,1554,1310,1898,1566,1822,1456,1510,1915,827,207,291,271,1286,718,439]⟩))
          (.leaf (⟨[(33,false),(15,true),(34,false),(62,false),(71,false)],[1898,1822,1566,1906,1310,1913,1554,1552,1914,1916,1021,1013,1378,1412,896,917,599,433,16]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(51,false),(32,true),(13,true),(43,true),(33,true),(15,true),(52,false),(53,true),(62,false)],[1441,1019,1518]⟩))
          (.leaf (⟨[(6,false),(16,true),(43,true),(15,true),(34,false),(62,false),(71,false)],[1917,1189,1552,1181,1898,1822,854,798,203,677,1162,1286,167,724,656,765,1918,1510,568,431]⟩)))
        (.fork 1
          (.leaf (⟨[(16,true),(43,true),(15,true),(34,false),(62,false),(71,false)],[1917,1898,1822,1189,1552,1181,1919,291,658,724,335,769,1276]⟩))
          (.fork 1
            (.leaf (⟨[(31,false),(51,true),(32,false),(16,false),(15,true),(52,false),(53,true),(71,false)],[1546,1160,1325]⟩))
            (.leaf (⟨[(5,true),(32,false),(16,false),(15,true),(34,false),(62,false),(71,false)],[1564,1917,1822,1898,1921,1533,647,718,641,203,199,1344,840,1286,1288,165,1664,1089,1105,922]⟩))))))

private def steps020 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(43,true),(15,true),(34,false),(62,false),(71,false)],[1920,1917,1898,1822,1564,1921,1922,854,784,685,337,753,212]⟩))
          (.leaf (⟨[(31,true),(51,true),(32,true),(16,false),(33,true),(15,true),(52,false),(34,false),(53,true),(71,false)],[1533,1149,1234,1338,1271]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(15,true),(34,false),(62,false),(71,false)],[1917,1898,1822,1920,1923,1273,1366,1924,1552,1236,1539]⟩))
          (.leaf (⟨[(31,false),(32,true),(15,true),(34,false),(62,false),(71,false)],[1822,1917,1273,1925,1898,1552,1216,1228,1539,1147,1582]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(7,true),(6,true),(13,false),(16,true),(44,true),(31,true),(43,false),(33,true),(71,false)],[1409,127,1058]⟩))
          (.leaf (⟨[(51,false),(32,true),(15,true),(34,false),(62,false),(71,false)],[1926,1822,1917,1273,1925,1898,1574,1582,1366,1624,1211,842,310,1927,1510,1498,1387]⟩)))
        (.fork 1
          (.leaf (⟨[(32,true),(15,true),(34,false),(62,false),(71,false)],[1925,1917,1822,1273,1926,1928,1533,1149,1220,1232,1261]⟩))
          (.leaf (⟨[(26,false),(42,false),(35,true),(32,false),(43,false),(33,true),(34,false),(53,true),(71,false)],[1444,1500,1439]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,true),(51,true),(32,false),(43,false),(33,true),(15,true),(52,false),(34,false),(53,true),(71,false)],[1533,1548,1271,1529,1261,1340,1930,957,1107,922]⟩))
          (.leaf (⟨[(15,true),(34,false),(62,false),(71,false)],[1898,1822,1917,1925,1929,1564,1931,1552,1546,1331,1325,1162]⟩)))
        (.fork 1
          (.leaf (⟨[(23,false),(31,false),(43,false),(34,false),(62,false),(71,false)],[1898,1932,1358,1302,1842,1346,1510,1378,883]⟩))
          (.leaf (⟨[(6,true),(35,true),(44,true),(31,false),(51,true),(33,true),(52,false),(34,false),(53,true)],[767,821,658]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(6,false),(24,false),(11,false),(44,true),(42,true),(17,false),(51,true),(52,false),(62,false),(71,false)],[854,138,825]⟩))
          (.leaf (⟨[(32,false),(43,false),(34,false),(62,false),(71,false)],[1898,1932,1358,1302,1842,1346,1822,1564,1257,1151,1348,1546,1933,979,985,1935,827,821,658]⟩)))
        (.fork 1
          (.leaf (⟨[(43,false),(34,false),(62,false),(71,false)],[1932,1302,1898,1358,1822,1346,1842,1936,1153,1552,1562,1175]⟩))
          (.fork 1
            (.leaf (⟨[(13,true),(33,true),(31,true),(14,true),(52,false),(34,false),(53,true),(62,false)],[1175,1151,1574]⟩))
            (.leaf (⟨[(23,true),(35,true),(51,true),(13,false),(33,true),(31,true),(15,false),(62,false)],[1437,1371,1038]⟩))))))

private def steps021 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,true),(31,true),(34,false),(62,false),(71,false)],[1898,1932,1358,1822,1302,1169,1937,1938,1824,685,205,834,852,645,786,1939,1510,416,373]⟩))
          (.leaf (⟨[(23,false),(7,true),(6,true),(33,false),(44,false),(43,true),(52,false),(34,false),(71,false)],[1426,1490,517]⟩)))
        (.fork 1
          (.leaf (⟨[(31,true),(34,false),(62,false),(71,false)],[1937,1932,1302,1898,1358,1822,1169,1940,1566,1304,1558,1167,1899,1145,1308,651,320,1941,1383,943,1462]⟩))
          (.leaf (⟨[(23,true),(7,true),(4,true),(51,false),(32,true),(33,false),(42,true),(12,true),(14,true),(15,false),(52,false),(34,false),(71,false)],[1568,1304,933,943,946,1512,513]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,false),(51,false),(33,false),(34,false),(62,false),(71,false)],[1898,1566,1942,1552,1937,1932,1302,1358,854,658,852,1943,1426,1378,517]⟩))
          (.leaf (⟨[(51,false),(33,false),(34,false),(62,false),(71,false)],[1898,1566,1942,1552,1937,1932,1302,1358,1822,1568,1944,229,800,806,724,827,1943,1941]⟩)))
        (.fork 1
          (.leaf (⟨[(33,false),(34,false),(62,false),(71,false)],[1942,1552,1937,1932,1302,1898,1358,1822,1566,1304,1945,1147,1329,1206,1824,757,796,1941,933,1469,946]⟩))
          (.leaf (⟨[(51,true),(34,false),(62,false),(71,false)],[1932,1937,1302,1942,1552,1946,1181,1308,1898,1822,1257,1236,1934,854,354,813]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,false),(34,false),(62,false),(71,false)],[1947,1946,1898,1932,1358,1302,1942,1552,1937,1181,1308,1615,1564,1153,1824,205,852,1510,1378,517]⟩))
          (.leaf (⟨[(34,false),(62,false),(71,false)],[1822,1898,1932,1358,1302,1937,1942,1552,1946,1181,1308,1948,1439,943,1138]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(14,true),(15,false),(24,false),(23,true),(43,true),(31,false),(62,false),(71,false)],[1949,1822,931,1134,887,935,1402]⟩))
          (.leaf (⟨[(15,false),(24,false),(23,true),(43,true),(52,false),(31,false),(62,false),(71,false)],[1949,1822,1358,1950,1194,880,1551,1011,1276]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,true),(33,true),(15,true),(24,false),(23,true),(43,true),(31,false),(62,false),(71,false)],[1949,1187,1822,1271,1230,1402,999]⟩))
          (.leaf (⟨[(7,true),(35,true),(12,false),(44,true),(14,false),(31,false),(34,true),(53,true)],[791,731,158]⟩)))
        (.fork 1
          (.leaf (⟨[(12,false),(33,true),(24,false),(23,true),(43,true),(52,false),(31,false),(62,false),(71,false)],[1949,1822,1951,1187,1952,1338,1551,1286,1451,926,957,1953,272,634,683]⟩))
          (.fork 1
            (.leaf (⟨[(7,false),(26,true),(17,false),(14,false),(13,false),(23,true),(52,false),(71,false)],[1338,272,342,505]⟩))
            (.leaf (⟨[(33,true),(24,false),(23,true),(43,true),(52,false),(31,false),(62,false),(71,false)],[1951,1949,1822,1187,1952,1338,1954,1221,1495,1124,1955,839,237,854]⟩))))))

private def steps022 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(7,true),(13,true),(35,true),(15,true),(43,true),(52,false),(62,false),(71,false)],[1949,1822,791,293,854]⟩))
          (.leaf (⟨[(24,false),(23,true),(43,true),(52,false),(31,false),(62,false),(71,false)],[1949,1822,1951,1956,1566,1551,1381,1408,1402,1453,1502,1183,1198,1957,796,628,435]⟩)))
        (.fork 1
          (.leaf (⟨[(33,false),(15,true),(23,true),(43,true),(52,false),(31,false),(62,false),(71,false)],[1822,1958,1105,1949,1566,1204,1381,917,1165,1019,1400,1414,1300,1957,921,796,96,435]⟩))
          (.leaf (⟨[(15,true),(23,true),(43,true),(52,false),(31,false),(62,false),(71,false)],[1958,1949,1822,1105,1959,1439,1395,1187,1230,896,945]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,true),(14,true),(15,false),(24,true),(23,true),(43,true),(31,false),(62,false),(71,false)],[1949,1822,1439,1395,1206,1414,997]⟩))
          (.leaf (⟨[(23,true),(43,true),(52,false),(31,false),(62,false),(71,false)],[1949,1822,1958,1960,1358,1961,1566,1551,1381,1194,1212,1400,941]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(17,true),(32,true),(33,false),(14,true),(15,false),(62,false),(71,false)],[1949,1822,1297,796,358,225]⟩))
          (.leaf (⟨[(33,false),(15,false),(43,true),(52,false),(31,false),(62,false),(71,false)],[1358,1962,1510,1949,1822,1566,1551,1165,1212,1490,1206,1963,791,517,854]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(7,true),(35,false),(25,true),(44,true),(33,true),(24,true),(43,true),(52,false),(53,true),(71,false)],[839,445,782]⟩))
          (.leaf (⟨[(17,true),(13,true),(25,true),(44,true),(33,true),(15,false),(24,true),(43,true),(52,false),(62,false),(71,false)],[1358,1822,1343,1949,1551,1221,1233,1965,218,358,287]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(17,false),(13,true),(32,false),(33,true),(15,false),(52,false),(31,false),(71,false)],[1276,354,656,169]⟩))
          (.leaf (⟨[(15,false),(43,true),(52,false),(31,false),(62,false),(71,false)],[1962,1510,1949,1822,1358,1964,1395,1490,1551,1343,1376,1160,1966,1298,1967,791,1668]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,true),(43,true),(52,false),(31,false),(62,false),(71,false)],[1968,1962,1510,1949,1822,1395,1187,1490,992,1551,945,1343,864]⟩))
          (.leaf (⟨[(7,true),(17,true),(13,true),(12,true),(33,false),(31,false),(34,true),(62,false)],[181,263,700]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(52,false),(31,false),(62,false),(71,false)],[1949,1822,1962,1510,1968,1969,1566,1551,1490,1021,1300,1183,951,887,1344,1576,1108,1165,1970,796,104,199]⟩))
          (.fork 1
            (.leaf (⟨[(7,false),(17,true),(11,false),(23,false),(16,false),(13,true),(43,false),(31,false),(62,false),(71,false)],[1554,1822,106,283,842,726,767]⟩))
            (.leaf (⟨[(11,false),(23,false),(16,false),(13,true),(52,false),(31,false),(62,false),(71,false)],[1510,1971,1554,1949,1822,1108,1972,441,486,98,283]⟩))))))

private def steps023 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(7,true),(25,true),(11,true),(24,true),(23,false),(13,true),(33,true),(43,false),(52,false),(34,true)],[441,69,486]⟩))
          (.leaf (⟨[(17,true),(23,false),(16,false),(13,true),(52,false),(31,false),(62,false),(71,false)],[1973,1510,1971,1554,1949,1822,953,1089,1356,1508,1974,734,726,281]⟩)))
        (.fork 1
          (.leaf (⟨[(23,false),(16,false),(13,true),(52,false),(31,false),(62,false),(71,false)],[1971,1554,1949,1822,1510,1973,1975,1216,1130,1238,883,957,1441,1376,1967,1974]⟩))
          (.leaf (⟨[(11,true),(16,false),(13,true),(52,false),(31,false),(62,false),(71,false)],[1976,1971,1554,1822,1003,1582,1218,911]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(7,true),(25,true),(11,false),(23,true),(16,false),(33,true),(62,false),(71,false)],[1132,1949,1822,441,625,140]⟩))
          (.leaf (⟨[(16,false),(13,true),(52,false),(31,false),(62,false),(71,false)],[1971,1554,1822,1976,1977,1132,1439,1238,1005,988,1414,1978,734,726,281]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(11,false),(23,true),(42,false),(13,true),(43,false),(52,false),(62,false),(71,false)],[1822,840,850,281,501,988]⟩))
          (.leaf (⟨[(22,false),(11,false),(23,true),(42,false),(16,true),(43,false),(62,false),(71,false)],[1822,1048,1496,1129]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(23,true),(13,true),(52,false),(31,false),(62,false),(71,false)],[1971,1554,1949,1979,1185,1822,1980,1981,1005,65,1216,130,239]⟩))
          (.leaf (⟨[(23,true),(13,true),(52,false),(31,false),(62,false),(71,false)],[1979,1949,1822,1982,1003,921,1546]⟩)))
        (.fork 1
          (.leaf (⟨[(7,true),(44,true),(17,true),(24,true),(23,false),(16,true),(33,true),(43,false),(52,false),(34,true)],[441,315,486]⟩))
          (.leaf (⟨[(13,true),(52,false),(31,false),(62,false),(71,false)],[1971,1554,1949,1822,1979,1185,1983,1510,945,1108,1297,1546,1382,949,1156,1984,840,850,281]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,false),(16,true),(13,false),(33,true),(43,false),(52,false),(62,false),(71,false)],[1949,1510,990,945]⟩))
          (.leaf (⟨[(7,false),(17,true),(14,false),(44,true),(24,false),(11,true),(13,false),(52,false),(62,false),(71,false)],[272,628,75]⟩)))
        (.fork 1
          (.leaf (⟨[(7,true),(12,true),(11,true),(23,true),(16,true),(15,true),(52,false),(62,false),(71,false)],[1949,107,237,854]⟩))
          (.fork 1
            (.leaf (⟨[(11,true),(16,true),(52,false),(31,false),(62,false),(71,false)],[1971,1554,1985,1986,1346,1949,1822,945,921,1498,1546,1158,875,1001,1500,1988,1955,1987]⟩))
            (.leaf (⟨[(7,false),(42,false),(14,false),(22,true),(23,true),(13,false),(43,false),(52,false),(53,true),(62,false)],[272,850,501]⟩))))))

private def steps024 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,true),(12,true),(44,true),(22,true),(26,true),(23,true),(16,true),(13,false),(43,false),(52,false),(62,false),(71,false)],[1346,1949,1822,1011,1047,1990,347,237,854]⟩))
          (.leaf (⟨[(6,false),(22,true),(26,true),(43,false),(52,false),(62,false),(71,false)],[1822,854,842,503]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(24,false),(11,false),(23,true),(16,true),(13,false),(43,false),(52,false),(62,false),(71,false)],[1058,1498,1992,1030,1346,1949,1991,237,60,1955,89]⟩))
          (.leaf (⟨[(24,false),(16,true),(52,false),(31,false),(62,false),(71,false)],[1985,1971,1989,1058,1554,1986,1346,1949,1822,1498,1992,235,1993,652,172,1226,791]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,true),(52,false),(31,false),(62,false),(71,false)],[1971,1985,1346,1554,1949,1822,1986,1989,1058,1994,1439,1105,1103,1226,896,1955,1992,237]⟩))
          (.leaf (⟨[(52,false),(31,false),(62,false),(71,false)],[1822,1971,1554,1985,1346,1995,1160,1344,1230,1273,1539,1271,1340]⟩)))
        (.fork 1
          (.leaf (⟨[(16,false),(43,false),(13,false),(31,false),(62,false),(71,false)],[1554,1949,1996,1346,1247,1822,1344,1166,1356,1539,1243,1218]⟩))
          (.leaf (⟨[(24,true),(32,false),(16,true),(33,true),(13,false),(52,true),(31,false),(34,true)],[1427,945,866]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(24,false),(32,false),(15,true),(43,false),(13,false),(52,true),(31,false),(62,false)],[1534,1030,1504,1075]⟩))
          (.leaf (⟨[(11,true),(25,false),(44,true),(24,false),(16,true),(14,false),(43,false),(13,false),(52,true),(31,false),(34,true),(53,true),(62,false)],[996,1117,923,1422,1953,172,638,777]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(11,false),(44,true),(22,true),(32,false),(43,false),(13,false),(31,false),(53,true)],[60,662,497]⟩))
          (.leaf (⟨[(43,false),(13,false),(31,false),(62,false),(71,false)],[1996,1949,1822,1554,1346,1247,1997,1249,1998,1498,1999,1489,2000,890,2001,833,237,842]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(24,false),(32,false),(14,false),(16,true),(13,false),(31,false),(62,false),(71,false)],[2002,1996,1949,1822,864,1030,1485,1489,936,1034,1285,1953,634,104,815]⟩))
          (.leaf (⟨[(7,false),(11,true),(24,false),(33,true),(16,true),(15,true),(43,true),(31,false),(62,false),(71,false)],[1996,1822,1117,1949,1247,634,628,323,291,17,158]⟩)))
        (.fork 1
          (.leaf (⟨[(33,true),(16,true),(15,true),(13,false),(31,false),(62,false),(71,false)],[2002,1996,1949,1822,1247,1249,1998,2003,2004,233,154,152,829,347,224]⟩))
          (.fork 1
            (.leaf (⟨[(24,false),(14,false),(44,true),(17,true),(33,false),(16,true),(31,false),(62,false),(71,false)],[1949,1822,1996,1281,918,1129,1458,1953,796,638,777]⟩))
            (.leaf (⟨[(16,true),(15,true),(13,false),(31,false),(62,false),(71,false)],[2002,1996,1949,1822,2005,1204,1281,1297,1198,1341,1150,2006,1081,1467,870]⟩))))))

private def steps025 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(15,true),(13,false),(31,false),(62,false),(71,false)],[2002,1996,1949,1822,2007,1344,1230,1319,1183,1356,1300,1218,1525,1953,176,182,218,777,1755,638,1132,947]⟩))
          (.leaf (⟨[(24,false),(32,false),(16,false),(35,true),(15,false),(43,true),(13,false),(52,true),(62,false),(71,false)],[1949,1822,1138,1449,1485,916,1036,1281]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(16,false),(15,false),(13,false),(52,true),(31,false),(34,true),(53,true),(62,false)],[176,358,777]⟩))
          (.leaf (⟨[(33,true),(16,false),(13,false),(31,false),(62,false),(71,false)],[1822,1949,1996,2008,2010,1344,1206,2002,1527,1148,2009,1427,1467,866,953,1060,441,573,360]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,false),(13,false),(31,false),(62,false),(71,false)],[1996,1949,1822,2011,1204,1300,1281]⟩))
          (.leaf (⟨[(33,false),(13,false),(31,false),(62,false),(71,false)],[2008,1949,2002,1822,1206,1996,2012,1285,1194,1551,1148,1295,1204,1823,2006]⟩)))
        (.fork 1
          (.leaf (⟨[(13,false),(31,false),(62,false),(71,false)],[1996,1949,1822,2002,2008,1206,2012,1285,1295,1194,1551,1953,2013,1998,916,628,431,487,154]⟩))
          (.leaf (⟨[(15,false),(42,false),(44,false),(16,true),(52,true),(31,false),(34,true),(53,true),(62,false)],[1194,1281,1285,1214]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,false),(33,true),(16,true),(31,false),(62,false),(71,false)],[1996,1822,1949,2014,1337,1185,2015,1249,1187,1498,1374,993]⟩))
          (.leaf (⟨[(7,false),(32,false),(43,false),(42,false),(33,true),(44,false),(52,true),(31,false),(34,true),(71,false)],[662,846,743]⟩)))
        (.fork 1
          (.leaf (⟨[(33,true),(16,true),(31,false),(62,false),(71,false)],[2014,1996,1822,1337,1949,1185,2015,1187,1247,1249,1178,1281,2016,1427,868,2017,233,65,12]⟩))
          (.leaf (⟨[(7,true),(35,true),(15,true),(43,true),(44,false),(13,true),(52,true),(31,false),(53,true),(62,false)],[293,781,690]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,true),(31,false),(62,false),(71,false)],[2014,1996,1949,1822,1337,2018,1554,1333,1212,1315,1534,1165,1328,1268,2019,714,342,179,1714]⟩))
          (.leaf (⟨[(24,false),(42,false),(33,false),(31,false),(62,false),(71,false)],[1554,2014,1996,2020,1300,1159,1132,1374,991]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(11,false),(25,false),(42,false),(17,false),(43,true),(52,true),(62,false),(71,false)],[1822,840,150,829]⟩))
          (.fork 1
            (.leaf (⟨[(15,true),(33,false),(31,false),(62,false),(71,false)],[2014,1822,1996,1554,1333,2020,1300,1159,1264,1949,1315,1183,1534,2021,1043,1019,1432,1400,991,2022,325,495,650]⟩))
            (.leaf (⟨[(24,true),(42,true),(51,true),(8,true),(4,false),(32,false),(43,true),(52,true),(31,false),(53,true)],[1471,585,362]⟩))))))

private def steps026 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(7,true),(33,false),(31,false),(62,false),(71,false)],[2023,2014,1822,1996,1554,1333,2020,1300,1159,1264,1949,273,173,217,700,646,648,2024,1950,414]⟩))
          (.leaf (⟨[(33,false),(31,false),(62,false),(71,false)],[2020,2014,1996,1949,1822,1554,1333,2023,1212,2025,358,796,717]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(43,true),(31,false),(62,false),(71,false)],[1949,2026,2014,1187,1822,1996,1333,2020,358,354,829,769,743,840,852,2024,1138,628,589]⟩))
          (.leaf (⟨[(24,false),(8,true),(43,true),(31,false),(62,false),(71,false)],[1949,1822,1996,777,2027,2026,2014,1187,1333,2020,1138,1142,1485,627,623,364]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(43,true),(31,false),(62,false),(71,false)],[2027,2026,1996,1949,1822,829,793,2028,1427,441,362]⟩))
          (.leaf (⟨[(24,true),(4,false),(32,false),(7,true),(33,true),(52,true),(31,false),(34,true)],[1427,441,362]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(31,false),(62,false),(71,false)],[2026,2020,2014,1996,1949,1822,1333,1187,2027,2029,352,745,683,743,194,340,2030,592,1950]⟩))
          (.leaf (⟨[(23,true),(24,false),(31,false),(62,false),(71,false)],[2020,1132,2031,1498,2014,1996,1949,1822,923,1005,1216]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(24,false),(31,false),(62,false),(71,false)],[2031,1498,2020,2014,1949,1216,1142,895]⟩))
          (.leaf (⟨[(24,false),(7,true),(31,false),(62,false),(71,false)],[2031,2026,2020,1996,1949,1822,1132,2032,2033,1281,1113,1218,928,833,745,842]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(7,true),(31,false),(62,false),(71,false)],[2034,2031,2026,1996,1949,842,2030,745]⟩))
          (.leaf (⟨[(7,true),(31,false),(62,false),(71,false)],[2020,2014,1996,1949,1822,2035,181,833,1218]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(4,true),(31,false),(62,false),(71,false)],[2036,2031,2026,2020,2014,1352,714,167]⟩))
          (.leaf (⟨[(15,true),(44,true),(31,false),(62,false),(71,false)],[2026,2020,2014,1996,1949,1822,1247,1325,1356]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(51,true),(14,false),(8,true),(7,false),(33,true),(16,false),(52,true),(34,true),(53,true)],[1427,585,100]⟩))
          (.fork 1
            (.leaf (⟨[(4,true),(31,false),(62,false),(71,false)],[2036,2031,2026,2020,2014,1996,1949,1822,2037,2038,358,281,1166,1356,1171,1216,2039,1498,1132,83]⟩))
            (.leaf (⟨[(31,false),(62,false),(71,false)],[1949,1996,2014,2020,2026,2031,2036,2040,842,840,182,743,852,662,1147]⟩))))))

private def steps027 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(52,true),(33,true),(13,true),(16,false),(4,false),(62,false),(71,false)],[2041,1949,1163,1356,1521,1523,840,276,741]⟩))
          (.leaf (⟨[(51,true),(52,false),(33,true),(13,true),(4,false),(62,false),(71,false)],[2041,1949,1822,1151,1533,1358,834,1187,1149,741,1340,1548,840,1215]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(14,true),(17,true),(52,false),(33,true),(13,true),(4,false),(62,false),(71,false)],[2041,1822,1175,2043,1949,862,852,189,722,1187,1584,1065,117,1134]⟩))
          (.leaf (⟨[(43,true),(7,true),(17,true),(33,true),(13,true),(16,false),(62,false),(71,false)],[2041,1949,1187,319,685,352]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,true),(13,true),(16,false),(4,false),(62,false),(71,false)],[2041,1949,1822,2042,2043,1366,1356,1173,1175,2044,2045,842,654,1548,665,189,1865,560,596,447]⟩))
          (.leaf (⟨[(52,false),(13,true),(16,false),(4,false),(62,false),(71,false)],[2046,1300,2041,1822,1566,1171,1173,834,694,1366,314,641,173,1354]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(16,false),(4,false),(62,false),(71,false)],[2041,1949,1822,2046,1300,2047,1545,1163,1281,694,1356,284,777,739,199,352]⟩))
          (.leaf (⟨[(52,true),(33,false),(8,true),(4,false),(31,true),(34,true),(53,true),(62,false)],[1545,777,694]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(16,false),(4,false),(62,false),(71,false)],[2048,308,2041,1949,1822,1300,2049,274,1566,231,675,793,314]⟩))
          (.leaf (⟨[(17,false),(44,false),(5,true),(52,false),(33,true),(16,false),(4,false),(34,true),(62,false)],[1366,314,741]⟩)))
        (.fork 1
          (.leaf (⟨[(51,false),(44,false),(5,true),(52,false),(33,true),(8,true),(13,false),(16,false),(62,false),(71,false)],[1338,2041,1582,1584,117,1132,1054,1397]⟩))
          (.leaf (⟨[(26,true),(51,true),(14,true),(44,false),(5,true),(42,true),(8,true),(16,false),(53,true),(71,false)],[1473,117,1050]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(52,false),(16,false),(4,false),(62,false),(71,false)],[2048,274,2050,1344,308,2041,1949,1822,1338,2051,2052,1145,1269,333,1224,1525,2053,1454,1038,1393]⟩))
          (.leaf (⟨[(52,false),(16,false),(4,false),(62,false),(71,false)],[2050,2048,308,2041,1822,274,2054,1533,709,1356,842,1584,117,1409,1132]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(43,true),(5,true),(14,true),(44,false),(52,true),(8,true),(16,false),(53,true),(71,false)],[1485,117,1050]⟩))
          (.fork 1
            (.leaf (⟨[(16,false),(4,false),(62,false),(71,false)],[2041,1949,1822,2048,308,1344,2050,2055,1545,1521,1326,822,1247,789,1346,1157,2056,962,1140,1397]⟩))
            (.leaf (⟨[(14,true),(5,true),(52,true),(13,false),(16,true),(4,false),(34,true),(53,true)],[1295,215,190,1281,345,192]⟩))))))

private def steps028 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(52,true),(13,false),(4,false),(62,false),(71,false)],[2041,1949,1822,1545,2057,2058,1326,1521,840,741,321,791,1210]⟩))
          (.leaf (⟨[(14,false),(7,true),(5,false),(44,false),(13,false),(16,true),(4,false),(34,true),(53,true)],[286,284,257,793,154]⟩)))
        (.fork 1
          (.leaf (⟨[(52,true),(13,false),(4,false),(62,false),(71,false)],[2057,2041,1949,1822,1545,2059,822,1521,840,2060,1295,1245,349,704]⟩))
          (.leaf (⟨[(44,false),(13,false),(4,false),(62,false),(71,false)],[2061,2057,2041,1949,1822,1338,834,1295,215,694,698,190,722,1245,1191,1181,1584,296,1071,117,898]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(22,false),(14,false),(43,false),(6,true),(7,true),(52,false),(16,true),(62,false),(71,false)],[1498,988,127]⟩))
          (.leaf (⟨[(13,false),(4,false),(62,false),(71,false)],[2057,2041,1949,1822,2061,2062,1237,310,298,733,687,296,237,1276,1202,1251,1551,1295,2063,1385,1419,1518]⟩)))
        (.fork 1
          (.leaf (⟨[(22,true),(33,false),(12,false),(32,true),(51,true),(17,false),(31,true),(53,true)],[1385,1369,960]⟩))
          (.leaf (⟨[(43,false),(44,true),(52,false),(4,false),(62,false),(71,false)],[2041,1949,2057,1237,2064,1235,1822,842,722,235,665,177,1358,1360,1348,786,1169,1151,2065,1498,494,1375]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,true),(52,false),(4,false),(62,false),(71,false)],[2057,2041,1949,1822,2066,1551,1343,1566,1358,1189]⟩))
          (.leaf (⟨[(33,true),(52,false),(4,false),(62,false),(71,false)],[2067,2064,2057,1949,1185,2043,1576]⟩)))
        (.fork 1
          (.leaf (⟨[(52,false),(4,false),(62,false),(71,false)],[2064,2057,2041,1949,2067,834,2068,694,177,153,840,1358,1191]⟩))
          (.leaf (⟨[(33,false),(4,false),(62,false),(71,false)],[1949,2064,2041,2069,1163,2057,1161,1822,1545,2049,694,760,1264,211,177,653,840,842,1313,1690,1262,912,1504,965]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(62,false),(71,false)],[2041,1949,1822,2057,2064,2069,1545,1161,1163,2070,1185,840,177,698,642,1541,1285,791,842,186,162,1872,1500,504,1427]⟩))
          (.leaf (⟨[(24,true),(12,false),(14,false),(3,false),(33,true),(52,true),(4,true),(31,true),(34,true)],[1427,373,12]⟩)))
        (.fork 1
          (.leaf (⟨[(43,false),(24,false),(7,true),(42,false),(14,false),(3,false),(52,true),(62,false),(71,false)],[2041,1949,1498,1500,381,1379,1699]⟩))
          (.fork 1
            (.leaf (⟨[(7,true),(13,true),(33,true),(52,true),(16,true),(62,false),(71,false)],[1949,1185,2041,1163,2071,179,1822,1545,183,2072,1502,2073,385,1189,20]⟩))
            (.leaf (⟨[(13,true),(33,true),(52,true),(16,true),(62,false),(71,false)],[1949,2071,2041,659,1822,1545,179,1163,1185,2074,852,846,1241,1523,2072,1498,628,369]⟩))))))

private def steps029 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(33,true),(52,true),(16,true),(62,false),(71,false)],[2075,1949,2071,2041,659,1822,1545,1326,286,1521,1241,1523,753,172,2072,2073]⟩))
          (.leaf (⟨[(33,true),(52,true),(16,true),(62,false),(71,false)],[1949,2071,2041,659,1822,2075,2076,1295,1245,1247,852,1346,657,685,762]⟩)))
        (.fork 1
          (.leaf (⟨[(13,false),(52,true),(16,true),(62,false),(71,false)],[2077,2041,1949,1822,1545,2071,1198,1285,183,802,1210,171]⟩))
          (.leaf (⟨[(52,true),(16,true),(62,false),(71,false)],[2071,2041,1949,1822,659,2077,2078,179,1161,1163,796,760,202,183,289,829,2073,1081,55,12]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(33,false),(16,true),(62,false),(71,false)],[2071,1822,2041,2079,1566,669,1949,1297,179,796,244,289,1251,692,1568,1235]⟩))
          (.leaf (⟨[(7,true),(33,false),(16,true),(62,false),(71,false)],[2080,2071,1822,2041,2079,1566,669,1949,1297,183,1198,250,731,645,1568]⟩)))
        (.fork 1
          (.leaf (⟨[(33,false),(16,true),(62,false),(71,false)],[2079,2071,2041,1949,1822,1566,1297,669,2080,2081,350,318,1167]⟩))
          (.leaf (⟨[(32,true),(7,false),(33,true),(52,false),(16,true),(4,true),(31,true),(34,true),(53,true),(62,false)],[1297,669,350,862,1245]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(51,true),(13,false),(16,true),(62,false),(71,false)],[2082,2079,2041,1949,1822,1533,1245,1338]⟩))
          (.leaf (⟨[(14,false),(7,false),(13,false),(16,true),(62,false),(71,false)],[2082,2079,2071,2041,1949,1822,1358,1338,1191,1189,1986,499,508,60,945]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(13,false),(16,true),(62,false),(71,false)],[2084,2071,2041,1949,852,2085,215,159,277,172]⟩))
          (.leaf (⟨[(13,false),(16,true),(62,false),(71,false)],[2082,2079,2071,2041,1949,2084,2086,183,681,1202,1576,1146,1624]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(17,false),(44,true),(12,false),(3,false),(33,true),(4,true),(31,true)],[1409,373,36]⟩))
          (.leaf (⟨[(44,true),(7,true),(16,true),(62,false),(71,false)],[2041,2071,183,1949,2087,179,2082,2079,1235,315,1276,2088,1510,450,363]⟩)))
        (.fork 1
          (.leaf (⟨[(7,true),(16,true),(62,false),(71,false)],[1949,2082,2087,1185,2071,179,2079,2041,183,2089,1576,1151,741,1358,854,1187,1340,2063,1872,1371,1492]⟩))
          (.fork 1
            (.leaf (⟨[(23,false),(16,true),(62,false),(71,false)],[2071,1949,2087,179,2079,1822,2041,2082,2090,2083,772,281,208,195,1510,1108,945]⟩))
            (.leaf (⟨[(16,true),(62,false),(71,false)],[2071,2041,1949,1822,2079,2082,2087,179,1185,2090,2083,772,281,1358,208,1187,193,720,2091,1003,1980]⟩))))))

private def steps030 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(23,true),(33,true),(52,false),(62,false),(71,false)],[2092,2071,2041,1132,373,98,647,481,1366,1356,1576,285]⟩))
          (.leaf (⟨[(44,true),(23,true),(33,true),(52,false),(62,false),(71,false)],[2093,2092,2071,2041,1949,1822,1533,1003,1366,1356,1344,285,681,852]⟩)))
        (.fork 1
          (.leaf (⟨[(51,false),(17,true),(7,false),(11,true),(23,true),(52,false),(62,false),(71,false)],[852,862,119]⟩))
          (.leaf (⟨[(51,false),(7,false),(11,true),(23,true),(52,false),(62,false),(71,false)],[2092,1366,2095]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(42,true),(23,true),(33,true),(52,false),(62,false),(71,false)],[2094,2093,2092,2071,1949,1822,681,2096,817,979,316]⟩))
          (.leaf (⟨[(23,true),(33,true),(52,false),(62,false),(71,false)],[2092,2071,2093,2094,2097,1344,1350,1576,45,167,911,210]⟩)))
        (.fork 1
          (.leaf (⟨[(13,false),(33,true),(52,false),(62,false),(71,false)],[2071,1822,2041,2098,1510,373,604,669,2092,1949,1344,992,681,1399,379,424]⟩))
          (.leaf (⟨[(33,true),(52,false),(62,false),(71,false)],[2071,2041,1822,2098,1510,373,604,669,2099,877,281,1108,10,189]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,false),(52,false),(62,false),(71,false)],[2071,1822,2041,2100,1566,669,2092,1300,1949,1510,604,385,1,1134,616,55,661,990]⟩))
          (.leaf (⟨[(52,false),(62,false),(71,false)],[2092,2071,2041,1822,2100,1300,1566,669,2101,363,140,935,1568,448,915]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(62,false),(71,false)],[2041,1949,1822,2102,1545,2092,2071,1379,1050,923,1300,1427,1498,829,683,540]⟩))
          (.leaf (⟨[(24,false),(11,true),(62,false),(71,false)],[2103,1949,2071,2041,2102,659,1822,1545,2092,592,829,777,1352,1498,414,873]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,true),(15,true),(24,true),(11,true),(52,true),(4,true),(31,true),(34,true)],[659,373,877,1247,873,40]⟩))
          (.leaf (⟨[(8,true),(11,true),(62,false),(71,false)],[2104,2103,2041,1949,1822,2102,1545,2092,2071,829,669,1352,2105,1300,1432,1281,1103,1264]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(62,false),(71,false)],[2103,1949,2071,2041,2102,659,2092,2104,2106,340,616,1163,1399,1344]⟩))
          (.fork 1
            (.leaf (⟨[(62,false),(71,false)],[1822,1949,2041,2071,2092,2102,1545,659,2103,2107,1132,1050,106,657,381,140,8,829,881,1352]⟩))
            (.leaf (⟨[(23,false),(34,true),(16,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2108,1110,1545,1517,1050,1054,1037,1163,1120]⟩))))))

private def steps031 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,true),(44,true),(33,false),(34,true),(24,true),(31,true),(71,false)],[2108,1461,1505,1399,1556]⟩))
          (.leaf (⟨[(34,true),(16,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2108,2109,1379,1427,1050,1545,2110,1114,1097,1163,1060]⟩)))
        (.fork 1
          (.leaf (⟨[(14,true),(22,false),(53,false),(44,true),(23,true),(16,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2111,2108,1097,1296,1048,1383,1391,1157,972]⟩))
          (.leaf (⟨[(8,true),(13,true),(51,true),(32,false),(12,true),(53,false),(44,true),(52,true),(71,false)],[2108,863,185,774]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(53,false),(44,true),(23,true),(16,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2111,2108,1282,1114,1294,1195,1505,1435,1362,1334,2113,336,108,571]⟩))
          (.leaf (⟨[(53,false),(44,true),(23,true),(16,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2111,2108,2114,1097,2112,1296,1403,1377,964]⟩)))
        (.fork 1
          (.leaf (⟨[(14,true),(25,false),(53,true),(44,true),(23,true),(34,false),(24,true),(31,true),(71,false)],[2108,1097,1169,972,1409,1103,1304]⟩))
          (.leaf (⟨[(44,true),(23,true),(16,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2111,2108,2115,1517,2116,924,1435,1391,968]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(34,false),(16,false),(24,true),(31,true),(11,false),(71,false)],[2108,1050,1403,1234,968,1037,1401,1039,1304]⟩))
          (.leaf (⟨[(16,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2108,2111,2118,2117,1110,920,1517,1535,1531,1424,1082,978,1199,1211,966]⟩)))
        (.fork 1
          (.leaf (⟨[(15,true),(35,false),(44,true),(23,false),(16,true),(31,true),(11,false),(52,true),(62,true)],[1365,1195,934]⟩))
          (.leaf (⟨[(53,false),(35,false),(44,true),(23,false),(34,false),(16,true),(24,true),(31,true),(11,false),(71,false)],[2108,934,1450,1143,1505,893,1048]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(44,true),(23,false),(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2119,2108,2121,1517,1337,1446,1535,1531,978]⟩))
          (.leaf (⟨[(53,true),(22,false),(35,true),(44,true),(34,false),(16,true),(24,true),(52,true),(62,true)],[1517,1337,1285,894]⟩)))
        (.fork 1
          (.leaf (⟨[(44,true),(23,false),(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2119,2108,2122,1403,2123,1486,1583,1353,1570,1622,1092]⟩))
          (.fork 1
            (.leaf (⟨[(8,false),(51,false),(42,false),(32,false),(13,true),(53,false),(34,false),(16,true),(52,true),(71,false)],[816,784,275]⟩))
            (.leaf (⟨[(53,false),(35,true),(23,false),(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2108,1403,2124,2119,1002,1000,1207,1161,1444,908,1411,1151,2125,701,449,498]⟩))))))

private def steps032 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,true),(23,false),(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2119,2108,1403,2126,1541,1285,886]⟩))
          (.leaf (⟨[(25,false),(35,false),(44,false),(34,false),(24,true),(11,false),(71,false)],[2108,1054,964,1418,1037]⟩)))
        (.fork 1
          (.leaf (⟨[(23,false),(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2119,2108,2124,2127,2128,1143,1517,932,1002,1161]⟩))
          (.leaf (⟨[(44,false),(53,false),(35,false),(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2119,2129,1081,2108,2128,1143,1304,1429,1397,1550]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,true),(44,true),(35,false),(15,false),(34,false),(16,true),(24,true),(71,false)],[2108,1143,1505,1348,1232,1017]⟩))
          (.leaf (⟨[(53,false),(35,false),(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2119,2129,1081,2108,2130,2131,1114,964,1097]⟩)))
        (.fork 1
          (.leaf (⟨[(8,true),(43,true),(32,true),(13,false),(14,false),(51,false),(33,true),(53,true),(52,true)],[829,769,264]⟩))
          (.leaf (⟨[(35,false),(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2119,2129,1081,2108,2132,1517,964,966,946,2128,1367,961,1193,1097,1199,936,1014,2133,468,80,695]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(35,true),(15,false),(23,true),(34,false),(24,true),(11,false),(52,true),(62,true)],[1517,1439,946]⟩))
          (.leaf (⟨[(25,false),(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2108,2129,2119,1081,2134,2135,1435,1403,1114,946,1452,1097,1437,1409,1411,1060,2125,701,449,550]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2119,2108,2129,1081,2134,1403,2136,1143,1304,1048,1397]⟩))
          (.leaf (⟨[(8,true),(17,true),(12,false),(53,true),(15,false),(51,false),(34,true),(16,true),(52,true)],[345,777,198]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(35,true),(24,true),(31,true),(11,false),(52,true),(71,false)],[2137,2119,2108,1309,1403,1575,1092,1541,1285,1048,2138,566,136,861]⟩))
          (.leaf (⟨[(35,true),(24,true),(31,true),(11,false),(52,true),(71,false)],[2137,2119,2108,1575,1403,1309,2139,1411,1449,986,978,1163]⟩)))
        (.fork 1
          (.leaf (⟨[(23,false),(51,false),(22,false),(15,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2140,2119,2108,980,1161,1446,932,1143]⟩))
          (.fork 1
            (.leaf (⟨[(17,false),(33,false),(51,false),(22,false),(15,false),(35,false),(16,true),(31,true),(11,false),(71,false)],[1048,1268,1274,1167]⟩))
            (.leaf (⟨[(51,false),(22,false),(15,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2140,2137,2119,2141,1427,2142,956,1131]⟩))))))

private def steps033 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(14,false),(32,false),(13,true),(25,false),(17,false),(22,false),(34,true),(16,true),(71,false)],[224,556,179]⟩))
          (.leaf (⟨[(22,false),(15,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2140,2137,2119,2108,2143,1521,1367,1348,1046,1583,1519,1054,1161,1163,1446,2144,863,581,142]⟩)))
        (.fork 1
          (.leaf (⟨[(51,true),(22,true),(15,false),(34,true),(16,true),(24,true),(31,true),(52,true),(71,false)],[2108,1521,1467,1367,1348]⟩))
          (.leaf (⟨[(8,true),(44,true),(13,false),(32,true),(23,false),(22,true),(24,true),(31,true),(11,false),(62,true)],[675,533,44]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(15,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2119,2137,2145,2146,1379,2140,2108,1106,1274,1401,1161,1377,1385,910,1054,2147,752,616,211]⟩))
          (.leaf (⟨[(15,false),(24,true),(31,true),(11,false),(52,true),(71,false)],[2137,2119,2108,2145,2148,1237,1143,1037,1054]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(31,true),(11,false),(52,true),(71,false)],[2108,2119,2137,2140,2149,1365,1081,2120,934,1002,881,1163,1000]⟩))
          (.leaf (⟨[(44,false),(35,false),(53,false),(22,false),(16,true),(24,false),(11,false),(52,true)],[898,1476,1406,1241]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(15,true),(22,false),(16,true),(31,true),(11,false),(52,true),(71,false)],[2108,1365,2150,1207,1161,2151,1353,1195,1048,914,1367]⟩))
          (.leaf (⟨[(44,true),(15,true),(22,false),(16,true),(31,true),(11,false),(52,true),(71,false)],[2152,2108,1365,1353,1195,1486,1058,1226,886,1449]⟩)))
        (.fork 1
          (.leaf (⟨[(15,true),(22,false),(16,true),(31,true),(11,false),(52,true),(71,false)],[2150,2108,1365,2152,2153,1002,1476,1054,1083]⟩))
          (.leaf (⟨[(44,false),(13,false),(15,false),(22,false),(16,true),(24,false),(11,false),(52,true),(71,false)],[2108,1054,1044,1042,1125,1367,982]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,true),(23,true),(44,true),(22,false),(16,true),(11,false),(52,true),(71,false)],[1131,1493,1048]⟩))
          (.leaf (⟨[(51,false),(13,false),(15,false),(22,false),(16,true),(24,false),(11,false),(52,true),(71,false)],[2155,982,980,2156,1092,1058,1343]⟩)))
        (.fork 1
          (.leaf (⟨[(13,false),(15,false),(22,false),(16,true),(24,false),(11,false),(52,true),(71,false)],[2108,2155,2157,1367,1583,1048]⟩))
          (.fork 1
            (.leaf (⟨[(51,true),(44,true),(13,true),(15,false),(16,true),(52,true),(71,false)],[2108,1313,1367,1583,1348]⟩))
            (.leaf (⟨[(8,true),(34,false),(33,true),(43,true),(24,true),(26,true),(53,false),(44,true),(52,true),(71,false)],[837,457,778]⟩))))))

private def steps034 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,true),(13,true),(15,false),(22,false),(16,true),(11,false),(52,true),(71,false)],[1337,2159,1092,1067,2156,1514,1114,1486,2150,1386,1370,1235,1177,2160,792,784,279]⟩))
          (.leaf (⟨[(8,false),(32,false),(34,false),(14,true),(53,false),(43,true),(13,true),(71,false)],[792,784,279]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(34,false),(25,false),(35,true),(14,true),(53,false),(33,true),(31,false),(24,true),(43,true),(13,true),(16,true),(52,true),(71,false)],[2162,449,420,384,275]⟩))
          (.leaf (⟨[(8,true),(32,true),(35,true),(53,false),(23,false),(33,true),(24,true),(52,true),(71,false)],[795,449,606]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(53,false),(23,false),(22,false),(44,false),(13,true),(16,true),(52,true)],[500,506,275]⟩))
          (.leaf (⟨[(53,false),(23,false),(33,true),(31,false),(24,true),(22,false),(44,false),(13,true),(16,true),(52,true),(71,false)],[1386,2165,449,2164,496,362,275]⟩)))
        (.fork 1
          (.leaf (⟨[(33,true),(23,false),(24,true),(44,false),(52,true),(8,true),(32,false),(53,true),(22,false),(71,false)],[2108,1517,1446,1573,449,1380,550,829]⟩))
          (.leaf (⟨[(23,false),(24,true),(44,false),(16,true),(52,true),(8,true),(32,false),(53,true),(22,false),(71,false)],[2108,1517,1365,1446,1285,2167,908,1091,1073,1120,930,2138]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(44,false),(16,true),(52,true),(8,true),(32,false),(53,true),(22,false),(71,false)],[2108,1365,1517,2168,593,601,206,1285,1414,1418,2150,923]⟩))
          (.leaf (⟨[(16,true),(52,true),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2108,1365,1337,2169,1044,1367,345,478,1368,701,281,189,202]⟩)))
        (.fork 1
          (.leaf (⟨[(15,false),(44,false),(24,false),(16,false),(52,true),(53,true),(22,false),(71,false)],[2108,1350,1020,1581]⟩))
          (.leaf (⟨[(44,false),(24,false),(52,true),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2170,2108,1050,2171,129,297,1087,546,366,1388,781]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(15,true),(44,true),(24,false),(16,false),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2108,1325,297,478,1368,329,1207,1290]⟩))
          (.leaf (⟨[(24,false),(52,true),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2170,2108,2172,2173,1020,1583,829,837,478]⟩)))
        (.fork 1
          (.leaf (⟨[(44,true),(52,true),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2108,2174,1517,2170,1031,2150,892,864,1414,229,1203,1199,281,648]⟩))
          (.fork 1
            (.leaf (⟨[(52,true),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2108,2170,2174,1517,2175,1050,1068,1091,1333,139,1290,1166,998,935,1207,593,206]⟩))
            (.leaf (⟨[(44,false),(24,true),(16,false),(52,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2108,1050,1490,1546,1087,877,1248]⟩))))))

private def steps035 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(15,false),(31,true),(44,true),(16,false),(52,false),(32,false),(53,true),(13,true),(71,false)],[2108,1248,1533,1205,1360]⟩))
          (.leaf (⟨[(31,true),(24,true),(16,false),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2108,2176,2177,1031,2178,297,1043,1207,70,1454,639]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(16,false),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2176,2108,2177,1031,2179,1376,864,1505,639,287,662]⟩))
          (.leaf (⟨[(44,true),(16,false),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2180,2176,2173,1020,2178,1080,1495,1376]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,false),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2176,2108,2180,2181,1050,1490,1087,1350,1138,1035]⟩))
          (.leaf (⟨[(17,true),(31,true),(23,true),(24,false),(16,true),(52,false),(32,false),(53,true),(13,true),(62,true)],[1129,1205,1428]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(24,false),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2182,2176,2108,1490,1546,2183,1044,297,359,1087,1207,1028,730,1191]⟩))
          (.leaf (⟨[(15,true),(44,true),(24,false),(16,true),(52,false),(53,true),(22,false),(13,true),(62,true)],[1325,1353,1466]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,false),(7,false),(44,true),(24,false),(52,false),(53,true),(22,false),(13,true),(62,true)],[1466,516,1327,821,988,488,1003]⟩))
          (.leaf (⟨[(24,false),(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2182,2176,2108,2184,317,2185,2186,1343,1078,324,1067,1512,558,821]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(11,false),(7,false),(44,true),(24,true),(16,true),(52,false),(53,true),(71,false)],[2108,1353,1343,1505,324,1118,104,599]⟩))
          (.leaf (⟨[(44,true),(24,true),(16,true),(52,false),(8,true),(53,true),(22,false),(13,true),(71,false)],[2108,317,1031,2188,1048,988,1143,281,287,490]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(32,false),(53,true),(22,false),(13,true),(71,false)],[2108,2176,2182,2187,2189,1490,1546,593,834,701,297,281,1246,202,179]⟩))
          (.leaf (⟨[(44,false),(24,true),(16,true),(52,false),(8,false),(32,false),(22,false),(13,true),(71,false)],[772,2108,1546,177,546,794,451]⟩)))
        (.fork 1
          (.leaf (⟨[(31,true),(44,true),(16,true),(52,false),(8,false),(32,false),(53,true),(13,true),(71,false)],[772,2108,691,177,856,744,1533]⟩))
          (.fork 1
            (.leaf (⟨[(24,true),(16,true),(52,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2190,2108,2191,1031,2192,1376,1143,1505,1048]⟩))
            (.leaf (⟨[(44,true),(16,true),(52,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2193,2190,772,2108,2185,2192,1376,880,1067,1199,29,1412,448,1235]⟩))))))

private def steps036 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,true),(52,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2190,772,2108,2193,2194,1490,1546,540,2183,165,1044]⟩))
          (.leaf (⟨[(44,false),(24,false),(16,false),(52,false),(53,true),(22,false),(13,true),(71,false)],[2108,1050,1490,1087,1350,1138,1035]⟩)))
        (.fork 1
          (.leaf (⟨[(15,false),(24,false),(52,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2195,2196,1020,2178,1080,1495,1376]⟩))
          (.leaf (⟨[(24,false),(52,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2195,2190,772,2196,2197,1325,856,1368,165]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(52,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2190,2108,772,2195,2198,2177,1031,140,451,527,587,786,1290,556,784,441,1327,2110,646]⟩))
          (.leaf (⟨[(44,true),(4,true),(24,true),(16,false),(8,false),(13,true),(71,false)],[2108,1031,527,140]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(16,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2199,2190,2108,1517,556,2200,1050,1068,1091,283,340]⟩))
          (.leaf (⟨[(44,false),(16,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2201,2199,2190,2108,1050,2171,540,1087,861,1388,506,546,1207,87,1368]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,false),(44,true),(24,false),(16,false),(52,true),(32,false),(22,false),(13,true),(62,true)],[1368,1327,1583,1166]⟩))
          (.leaf (⟨[(43,true),(5,true),(34,false),(31,true),(16,false),(52,true),(8,false),(53,true),(13,true)],[1333,653,256]⟩)))
        (.fork 1
          (.leaf (⟨[(16,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2199,2190,2108,2201,2202,2203,1545,784,2204,1394,665,1199,252]⟩))
          (.leaf (⟨[(24,false),(32,false),(53,true),(22,false),(13,true),(71,false)],[2199,2205,1337,2108,1365,2190,1044,540,1367,1333,299,1368,478,544,1205,111,583,908]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(53,true),(22,false),(13,true),(71,false)],[2108,2190,2199,2205,1365,1337,2206,1517,556,564,275,861,273,784,200,179]⟩))
          (.leaf (⟨[(52,true),(44,false),(24,true),(16,true),(53,true),(22,false),(13,true),(71,false)],[2207,2108,1365,1161,1517,1414,1285,1299,904,1212,1441]⟩)))
        (.fork 1
          (.leaf (⟨[(8,false),(33,false),(17,false),(34,true),(25,false),(15,false),(16,true),(22,false),(13,true),(71,false)],[556,244,179]⟩))
          (.fork 1
            (.leaf (⟨[(25,false),(15,false),(44,false),(24,true),(16,true),(53,true),(22,false),(13,true),(71,false)],[2207,2108,2208,1490,1435,1418,1414,1297,921,1531,1032,1441,2209,669,593,834]⟩))
            (.leaf (⟨[(15,false),(44,false),(24,true),(16,true),(53,true),(22,false),(13,true),(71,false)],[2207,2108,2208,1490,1435,2210,1017,929,1200]⟩))))))

private def steps037 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(24,true),(16,true),(53,true),(22,false),(13,true),(71,false)],[2207,2108,2208,1490,1435,2211,1087,1255,898]⟩))
          (.leaf (⟨[(15,true),(8,false),(52,false),(44,true),(24,true),(32,true),(53,true),(13,true),(71,false)],[1171,2108,1031,1325,1043,856,38,751]⟩)))
        (.fork 1
          (.leaf (⟨[(26,false),(15,false),(12,false),(8,false),(11,false),(32,true),(53,true),(62,true)],[38,136,751]⟩))
          (.leaf (⟨[(24,true),(16,true),(53,true),(22,false),(13,true),(71,false)],[2207,2108,2212,1337,1031,2189,1171,2213,2214,1067,1441,1074,872,1535]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,true),(16,true),(53,true),(22,false),(13,true),(71,false)],[2215,2207,2108,1337,2185,1171,880,1535,1173,1360]⟩))
          (.leaf (⟨[(8,false),(52,true),(34,false),(31,false),(44,false),(24,false),(53,true),(22,false),(62,true)],[540,732,861]⟩)))
        (.fork 1
          (.leaf (⟨[(15,false),(16,true),(53,true),(22,false),(13,true),(71,false)],[2216,2215,2207,2108,1044,1173,1297,880,1412,1253,941,1370,1490,1259,986,2217,761,307,1845]⟩))
          (.leaf (⟨[(8,true),(35,true),(23,true),(15,true),(44,false),(16,true),(32,true),(22,false),(71,false)],[2108,429,359,546]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,true),(53,true),(22,false),(13,true),(71,false)],[2207,2108,2215,2216,2218,1365,1255,1490,1087,898,1309,1207,886,878,1355,2219,138,732,293]⟩))
          (.leaf (⟨[(8,false),(26,false),(51,false),(31,false),(52,false),(32,true),(53,true),(22,false),(71,false)],[2108,856,400,751]⟩)))
        (.fork 1
          (.leaf (⟨[(52,false),(44,false),(53,true),(22,false),(13,true),(71,false)],[2220,1050,2207,2108,1490,2196,1087,867,1091,1350,979,1035,1412,2221,793,601,324]⟩))
          (.leaf (⟨[(11,true),(23,true),(52,true),(53,true),(22,false),(13,true),(71,false)],[2220,2207,2108,991,1087,867,1188,1020,1573,1441,1412]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,true),(44,true),(11,false),(23,true),(8,true),(52,true),(16,false),(53,true),(22,false),(13,true),(62,true)],[1517,1495,609,1020,62,297]⟩))
          (.leaf (⟨[(23,true),(8,true),(52,true),(53,true),(22,false),(13,true),(71,false)],[2220,2207,2108,2223,1050,1171,2224,966,892,1177,1435,1535,1076]⟩)))
        (.fork 1
          (.leaf (⟨[(8,true),(14,true),(26,true),(33,true),(51,false),(31,true),(44,true),(32,true),(53,true),(13,true)],[669,675,1865]⟩))
          (.fork 1
            (.leaf (⟨[(31,true),(11,false),(23,false),(52,true),(53,true),(22,false),(13,true),(71,false)],[2207,2220,1050,1171,2108,1535,1545,1173,1531,910,886,970,976,2226,118,2204]⟩))
            (.leaf (⟨[(11,false),(23,false),(52,true),(53,true),(22,false),(13,true),(71,false)],[2220,2207,2108,1050,1171,2227,892,868,1517,1323,878]⟩))))))

private def steps038 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(43,true),(17,false),(52,true),(34,false),(12,false),(31,false),(16,false),(32,true)],[194,256,655]⟩))
          (.leaf (⟨[(44,true),(31,false),(11,true),(23,false),(16,false),(32,true),(53,true),(22,false),(13,true),(62,true)],[1031,1171,880,892,868,1325,1323,925,1177,1370,1410,1520,1273,1238,2229,761,561,478]⟩)))
        (.fork 1
          (.leaf (⟨[(31,false),(11,true),(23,false),(53,true),(22,false),(13,true),(71,false)],[2220,2207,2108,2230,1218,1255,939,1350,1122,1323]⟩))
          (.leaf (⟨[(8,true),(33,true),(51,false),(24,false),(31,true),(32,true),(53,true),(22,false),(62,true)],[669,761,478]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(31,true),(11,true),(53,true),(22,false),(13,true),(71,false)],[2207,867,2108,1531,1173,2220,2222,1068,1350,1517,927,889,1075,1196,1220,2232,506,2204]⟩))
          (.leaf (⟨[(3,true),(51,false),(44,true),(23,false),(32,true),(53,true),(22,false),(62,true)],[751,667,476]⟩)))
        (.fork 1
          (.leaf (⟨[(31,true),(11,true),(53,true),(22,false),(13,true),(71,false)],[2220,2207,2108,867,2233,1031,1171,1535,2234,252,669,2232,378]⟩))
          (.leaf (⟨[(23,true),(11,true),(71,false),(53,true),(22,false),(13,true)],[2223,1003,2222]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,false),(11,true),(71,false),(53,true),(22,false),(13,true)],[2231,2236]⟩))
          (.leaf (⟨[(11,true),(53,true),(71,false),(22,false),(13,true)],[2235,2237]⟩)))
        (.fork 1
          (.leaf (⟨[(52,false),(35,false),(23,true),(17,true),(12,false),(44,true),(11,false),(16,false),(13,true),(71,false)],[2108,1286,1327,1097,1072]⟩))
          (.leaf (⟨[(23,true),(31,false),(53,true),(22,false),(13,true),(71,false)],[2207,2220,2238,1050,1171,892,884,1453,904,2108,1451,2239,1573,1517,2225,448,260,417]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,false),(53,true),(22,false),(13,true),(71,false)],[2207,2220,2238,1050,1171,2108,884,892,1453,904,2240,868,1327,1265,1370]⟩))
          (.leaf (⟨[(53,true),(22,false),(13,true),(71,false)],[2108,2207,2220,2238,1050,1171,2241,1173,1531,1535,1048,874,976,1165,970,1441,1433,1072,2228]⟩)))
        (.fork 1
          (.leaf (⟨[(44,true),(23,false),(31,true),(11,false),(22,false),(13,true),(71,false)],[2242,1486,1110,2108,1353,2161,1108,1237,1205,1239,1426,2121]⟩))
          (.fork 1
            (.leaf (⟨[(23,false),(31,true),(11,false),(22,false),(13,true),(71,false)],[2242,1110,1486,2243,1490,1000,1161,2150,2154,1157,916]⟩))
            (.leaf (⟨[(52,true),(44,false),(31,true),(11,false),(53,false),(22,false),(71,false)],[1050,2108,2150,2154,1476,1044,1367]⟩))))))

private def steps039 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(12,false),(51,true),(34,true),(24,false),(17,true),(14,true),(16,true),(11,false)],[257,339,22]⟩))
          (.leaf (⟨[(44,false),(31,true),(11,false),(22,false),(13,true),(71,false)],[2244,2242,2108,1050,1000,2245,1488,997,1484,1048,1205,1097,1406,1394,1476,943,2246,540,828,299]⟩)))
        (.fork 1
          (.leaf (⟨[(17,true),(24,false),(16,true),(44,true),(31,true),(11,false),(53,false),(13,true),(71,false)],[2108,1237,1205,1570,1456,1327,1067,1114]⟩))
          (.leaf (⟨[(24,false),(16,true),(31,true),(11,false),(22,false),(13,true),(71,false)],[2247,2242,2108,2248,1088,1048,1327,1353,1114,1102,1067]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(52,false),(24,true),(44,true),(11,false),(53,false),(22,false),(71,false)],[2108,1048,1112,1505]⟩))
          (.leaf (⟨[(16,true),(31,true),(11,false),(22,false),(13,true),(71,false)],[2247,2244,2242,2108,2249,2150,2250,1097,1143,1114]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(16,false),(44,true),(23,true),(31,true),(11,false),(53,false),(13,true),(71,false)],[2150,1116,1391,1409,1043,1248]⟩))
          (.leaf (⟨[(26,true),(16,false),(44,true),(23,true),(31,true),(11,false),(53,false),(13,true),(71,false)],[2252,2108,1391,1009,912,1278,1199]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(32,true),(25,true),(12,false),(35,false),(26,false),(16,false),(23,true),(11,false)],[38,260,425]⟩))
          (.leaf (⟨[(31,true),(11,false),(22,false),(13,true),(71,false)],[2242,2108,2244,2247,2251,2252,2253,1138,1207,1195,966,1278,2254,675,305,598]⟩)))
        (.fork 1
          (.leaf (⟨[(35,false),(15,true),(25,true),(12,false),(32,true),(26,false),(34,true),(23,true),(16,false),(11,false),(53,false),(22,false),(13,true),(62,true)],[2254,297,502,402,427]⟩))
          (.leaf (⟨[(8,true),(35,true),(15,true),(52,true),(26,false),(34,true),(53,false),(22,false),(13,true),(62,true)],[297,789,502]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(25,true),(12,false),(32,true),(26,false),(23,true),(16,false),(11,false)],[38,148,425]⟩))
          (.leaf (⟨[(15,true),(25,true),(12,false),(32,true),(26,false),(34,true),(23,true),(16,false),(11,false),(53,false),(22,false),(13,true),(62,true)],[2258,1116,2256,2257]⟩)))
        (.fork 1
          (.leaf (⟨[(12,false),(26,false),(23,true),(16,false),(31,false),(11,false),(53,false),(22,false),(13,true),(62,true)],[1116,1384,884,892,2259,880,872,1427]⟩))
          (.fork 1
            (.leaf (⟨[(8,true),(24,false),(17,true),(15,true),(12,true),(32,true),(26,false),(44,true),(53,false),(13,true)],[231,305,598]⟩))
            (.leaf (⟨[(26,false),(16,false),(44,true),(11,false),(22,false),(13,true),(71,false)],[2255,884,2242,1110,2108,1384,1116,2260,1199,1159,872,1048,917,1012,1201,2261,392,148,417]⟩))))))

private def steps040 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(15,true),(32,true),(26,true),(23,true),(44,true),(31,false),(22,false),(13,true)],[1043,437,305,376]⟩))
          (.leaf (⟨[(16,false),(44,true),(11,false),(22,false),(13,true),(71,false)],[2255,2242,2108,1110,884,2262,1009,1114,864,1463,872,2263,140,348,417]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(23,true),(16,true),(44,true),(11,false),(53,false),(13,true),(71,false)],[1067,1009,1114]⟩))
          (.leaf (⟨[(8,false),(43,false),(25,true),(32,true),(26,false),(23,true),(31,false),(22,false)],[400,566,425]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(44,true),(11,false),(22,false),(13,true),(71,false)],[2264,2255,2242,2108,2265,1384,1412,1235,896,1414,1311,872,1353,1083,2266,257,305,756]⟩))
          (.leaf (⟨[(44,true),(11,false),(22,false),(13,true),(71,false)],[2255,2242,2108,2264,2267,1486,1386,1353,1235,1225,2161,922]⟩)))
        (.fork 1
          (.leaf (⟨[(15,false),(23,false),(11,false),(22,false),(13,true),(71,false)],[2268,1490,1050,2255,2242,2108,872,2166,1476,1104,1367]⟩))
          (.leaf (⟨[(23,false),(11,false),(22,false),(13,true),(71,false)],[2242,2268,1000,1050,2255,2108,1486,1386,1490,2165,2269,1309,1267,1315,359,1412,1368,1532,774,457]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(15,true),(23,true),(44,false),(31,false),(11,false),(53,false),(22,false),(71,false)],[1000,1050,2108,1099,1384,902,1267,929,1414]⟩))
          (.leaf (⟨[(35,false),(11,false),(22,false),(13,true),(71,false)],[2255,2242,2268,2270,2271,872,1000,1050,2108,896,1414,1311,1265,997,1550]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(11,false),(22,false),(13,true),(71,false)],[2272,2255,2242,2268,2270,2271,872,1000,1050,1542,1546,1384,997,1449,1437,1514,2163]⟩))
          (.leaf (⟨[(11,false),(22,false),(13,true),(71,false)],[2242,2108,2255,2268,1000,2270,2271,872,2273,1433,1153,1032]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,true),(14,true),(32,true),(44,false),(23,true),(11,true),(22,false),(62,true)],[913,909,1265,1044]⟩))
          (.leaf (⟨[(14,true),(32,true),(31,false),(44,false),(23,true),(11,true),(53,false),(22,false),(13,true),(62,true)],[2275,1532,1095,979,1408,1404,1435]⟩)))
        (.fork 1
          (.leaf (⟨[(8,true),(26,true),(15,true),(51,true),(33,false),(31,false),(23,true),(11,true),(22,false),(62,true)],[129,603,368]⟩))
          (.fork 1
            (.leaf (⟨[(33,false),(32,true),(31,false),(44,false),(23,true),(22,false),(13,true),(71,false)],[2242,2108,2274,2276,1168,1532,1085,979,915,1212,1558,1408,921,2277,524,348,417]⟩))
            (.leaf (⟨[(32,true),(31,false),(44,false),(23,true),(22,false),(13,true),(71,false)],[2274,2242,2108,2276,1168,2278,1433,911,1412,1589]⟩))))))

private def steps041 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,false),(44,false),(23,true),(22,false),(13,true),(71,false)],[2274,2242,2279,1542,1546,991]⟩))
          (.leaf (⟨[(43,true),(44,false),(23,true),(22,false),(13,true),(71,false)],[2280,2274,2242,991,1488,889,997,891,1282]⟩)))
        (.fork 1
          (.leaf (⟨[(33,true),(16,true),(34,true),(31,true),(44,false),(11,true),(13,true),(71,false)],[889,877,1185,1502]⟩))
          (.leaf (⟨[(8,false),(35,true),(42,true),(12,false),(14,false),(25,false),(53,false),(22,false),(71,false)],[2108,556,220,699]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(23,true),(22,false),(13,true),(71,false)],[2274,2242,2280,867,2281,1550,889,1488,1163,923,1342,2282,1538,1313,1191,1256,1260,2283,119,711,206]⟩))
          (.leaf (⟨[(34,true),(14,false),(31,true),(23,true),(22,false),(13,true),(71,false)],[2274,867,2108,2284,1031,2242,889,1514,1085,979,1136,1207,1458,1290,1561,2144,1500,1772,603]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(31,true),(23,true),(22,false),(13,true),(71,false)],[2274,2108,2284,1031,2242,2285,1282,1195,903,1102]⟩))
          (.leaf (⟨[(8,true),(15,false),(17,false),(35,true),(42,true),(26,false),(31,true),(44,true),(11,true),(13,true)],[73,711,134]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,true),(23,true),(22,false),(13,true),(71,false)],[2274,2108,2284,1031,2242,867,2286,1327,1009,1472,1442,1512,1440,1209,1207,1203,991,1362,2287,230,566,107]⟩))
          (.leaf (⟨[(14,true),(23,true),(22,false),(13,true),(71,false)],[2288,2274,2108,2284,1031,2242,1327,1009,1368,1514,1412,925]⟩)))
        (.fork 1
          (.leaf (⟨[(51,false),(25,true),(26,false),(14,false),(31,false),(24,false),(44,true),(23,true),(11,true),(53,false),(22,false),(13,true)],[1384,1102,909,1472,1100,1015,2266,73,307,368]⟩))
          (.leaf (⟨[(8,true),(35,true),(51,true),(33,false),(32,true),(31,false),(44,true),(11,true),(22,false),(13,true)],[73,771,368]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(23,true),(22,false),(13,true),(71,false)],[2289,2288,2274,2108,2284,1031,2242,1384,1412,1102,921,909,1126,2290,979,1404,2291,400,348,425]⟩))
          (.leaf (⟨[(8,false),(25,true),(51,true),(33,false),(23,true),(22,false),(13,true),(71,false)],[2284,2292,1067,2289,2288,2274,2108,1031,2242,348,340,69,591,372]⟩)))
        (.fork 1
          (.leaf (⟨[(8,true),(51,true),(33,false),(26,true),(31,false),(44,true),(23,true),(11,true),(22,false),(13,true)],[73,603,368]⟩))
          (.fork 1
            (.leaf (⟨[(51,true),(33,false),(23,true),(22,false),(13,true),(71,false)],[2274,2108,2292,1035,2289,2288,2284,1031,2242,2294,2293,1414,1392,1396,632,969,849,348]⟩))
            (.leaf (⟨[(32,true),(23,true),(22,false),(13,true),(71,false)],[2274,2108,2292,1035,2289,2288,2284,1031,2242,1433,2295,1578,1570,1057,1362,2263,584,348,417]⟩))))))

private def steps042 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(22,false),(13,true),(71,false)],[2274,2242,2108,2284,1031,2288,2289,2292,1035,2296,1542,1368,1154,1057,2295,957,1290]⟩))
          (.leaf (⟨[(26,true),(31,false),(44,true),(43,true),(23,false),(11,true),(53,false),(22,false),(13,true),(62,true)],[1386,1031,1035,1057,1374,1177,1549,986,868,1378,957,1221,1370,1128,2291,500,348,563]⟩)))
        (.fork 1
          (.leaf (⟨[(31,false),(44,true),(22,false),(13,true),(71,false)],[2242,2297,1486,2274,2108,1386,2298,1384,1412,1177,1235,1122]⟩))
          (.leaf (⟨[(32,true),(26,false),(44,true),(22,false),(13,true),(71,false)],[2299,2274,2108,1031,2242,2297,1486,1535,1472,1512,1514,1015,1527,889,1053,1304]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(44,true),(22,false),(13,true),(71,false)],[2274,2108,1031,2242,2297,1486,2300,1444,1440,1561]⟩))
          (.leaf (⟨[(8,false),(34,false),(17,false),(32,true),(52,true),(12,false),(31,true),(23,false),(53,false),(22,false)],[500,262,657]⟩)))
        (.fork 1
          (.leaf (⟨[(44,true),(22,false),(13,true),(71,false)],[2242,2297,1486,2274,2108,1031,2299,2301,903,901,1057,1438,1284,1278,1205,1561,1583,2302,675,81,478]⟩))
          (.leaf (⟨[(34,false),(12,false),(32,true),(24,true),(42,false),(44,false),(11,true),(53,false),(71,false)],[1282,1558,913]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(17,true),(15,true),(22,false),(13,true),(71,false)],[2242,2297,1486,2274,2108,129,319,606]⟩))
          (.leaf (⟨[(32,true),(42,false),(22,false),(13,true),(71,false)],[2297,2242,2303,1482,1490,1486,2274,1159,2304,1165,986,1010,868,1161,2305,500,348,657]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(22,false),(13,true),(71,false)],[2297,2303,1490,2274,2242,2108,1035,1482,2306,1388,1538,901,955,2166,1218]⟩))
          (.leaf (⟨[(42,false),(22,false),(13,true),(71,false)],[2307,2297,2303,1490,2242,1486,2274,1482,1472,1073,1315,1350]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(16,false),(24,true),(44,false),(23,false),(11,true),(53,false),(22,false),(71,false)],[2108,1388,1278,955]⟩))
          (.leaf (⟨[(8,false),(12,false),(32,true),(16,false),(52,true),(23,false),(53,false),(22,false),(71,false)],[1486,500,252,655]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(22,false),(13,true),(71,false)],[2308,2307,2297,2303,1490,2242,1486,2274,1013,1122,1319,1362,2309,1159,1525,1527,1218,1304,2310,189,339,234]⟩))
          (.fork 1
            (.leaf (⟨[(22,false),(13,true),(71,false)],[2242,2297,1486,2303,1490,2307,2308,2311,1476,1313,1315,1138]⟩))
            (.leaf (⟨[(16,false),(42,true),(23,false),(53,false),(13,true),(71,false)],[2312,2108,1110,1025,1035,1130,1128,1122,995]⟩))))))

private def steps043 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(33,true),(12,true),(17,true),(14,false),(51,false),(42,true),(22,true),(62,true)],[1025,521,251,84]⟩))
          (.leaf (⟨[(32,true),(25,true),(52,true),(24,false),(16,true),(42,true),(23,false),(53,false),(44,false),(22,true),(13,true),(62,true)],[1023,1104,1355,995,1102,1313,1377,1299,1168,1532,895,2314,600,728,535]⟩)))
        (.fork 1
          (.leaf (⟨[(52,true),(24,false),(42,true),(23,false),(53,false),(44,false),(13,true),(71,false)],[2313,2312,2108,1313,1514,1023,1104,1355,1025,2315,1542,914,893]⟩))
          (.leaf (⟨[(12,true),(25,true),(52,false),(16,true),(53,false),(44,false),(22,true),(13,true)],[895,893,1544]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,true),(52,false),(24,false),(16,true),(42,true),(23,false),(53,false),(44,false),(22,true),(13,true),(62,true)],[1355,1025,1494,1492,2317,934,922,1209,918,910,2246,600,828,535]⟩))
          (.leaf (⟨[(24,false),(42,true),(23,false),(53,false),(44,false),(13,true),(71,false)],[2313,2312,2108,2316,2318,1104,1108,1039,1023,1512,1124,977]⟩)))
        (.fork 1
          (.leaf (⟨[(42,true),(23,false),(53,false),(44,false),(13,true),(71,false)],[2312,2108,2313,2319,1017,1037,1494,1120,1021,1013,983,1092,1108,2150,1212,1405,1181,934]⟩))
          (.leaf (⟨[(25,false),(52,true),(16,true),(23,false),(53,false),(44,false),(13,true),(71,false)],[2108,2312,2320,1482,1037,1494,1120,1021,1467,989,2150,1212,1528,1395,2163,2164,118,816,275]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(52,true),(16,true),(23,false),(53,false),(44,false),(13,true),(71,false)],[2108,2312,2320,1482,1037,2321,995,1328,1073,2150,1168,895,883,1558]⟩))
          (.leaf (⟨[(52,false),(23,false),(53,false),(44,false),(13,true),(71,false)],[2108,2312,2320,1482,1037,1576,983,1330,1120,1340,1019]⟩)))
        (.fork 1
          (.leaf (⟨[(23,false),(53,false),(44,false),(13,true),(71,false)],[2312,2108,2320,1482,1037,2323,2322,1350,1128,1019,995,1342]⟩))
          (.leaf (⟨[(33,false),(24,false),(14,false),(25,true),(11,false),(52,true),(26,false),(44,false),(22,true)],[912,1408,1377]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(24,false),(14,false),(11,false),(43,true),(52,true),(26,false),(42,false),(44,false),(22,true)],[524,116,485]⟩))
          (.leaf (⟨[(25,true),(16,false),(42,false),(53,false),(44,false),(13,true),(71,false)],[2324,2312,1350,981,1576,1578,991,2108,1039,995,1019,1328,2325,1205,1218,871,2326,297,245,666]⟩)))
        (.fork 1
          (.leaf (⟨[(16,false),(42,false),(53,false),(44,false),(13,true),(71,false)],[2324,2312,1350,981,1576,1578,991,2327,1514,2119,1218,1532,883]⟩))
          (.fork 1
            (.leaf (⟨[(42,false),(53,false),(44,false),(13,true),(71,false)],[2324,2312,2108,2328,993,1576,981,1330,983,999,1502,1348,2317,1085,878,1182,1151,2246,1538,524,828,363]⟩))
            (.leaf (⟨[(5,true),(12,false),(31,true),(11,false),(24,false),(42,true),(23,true),(22,true)],[365,483,22]⟩))))))

private def steps044 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,true),(31,true),(51,true),(43,false),(24,false),(25,true),(52,false),(53,false),(44,false),(13,true),(71,false)],[2329,2324,979,2312,2317,2330,834,838,477,177,22]⟩))
          (.leaf (⟨[(31,true),(33,false),(51,true),(43,false),(15,false),(24,false),(25,true),(52,false),(53,false),(44,false),(13,true),(71,false)],[2329,2324,979,2312,2331,1116,1342,1306,943,2330,834,322,477]⟩)))
        (.fork 1
          (.leaf (⟨[(33,false),(51,true),(43,false),(15,false),(24,false),(25,true),(52,false),(53,false),(44,false),(13,true),(71,false)],[2329,2324,979,2312,2332,1212,1408,1542,1544,1188,941,1156,2246,708,828,477]⟩))
          (.leaf (⟨[(33,true),(43,false),(25,true),(42,true),(23,true),(53,false),(44,false),(22,true)],[1393,1373,1550]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,false),(15,false),(24,false),(25,true),(52,false),(53,false),(44,false),(13,true),(71,false)],[2329,2324,2312,2108,2334,2333,1512,1362,1360,1522,1035,905,2330,834,86,67]⟩))
          (.leaf (⟨[(15,false),(24,false),(25,true),(52,false),(53,false),(44,false),(13,true),(71,false)],[2329,2324,2108,2335,1507,997,1102]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(25,true),(52,false),(53,false),(44,false),(13,true),(71,false)],[2324,2312,2108,2336,1039,981,1512]⟩))
          (.leaf (⟨[(25,true),(52,false),(53,false),(44,false),(13,true),(71,false)],[2329,2324,2312,2108,2337,985,1037,1017,1340,1469,1019,1362]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(25,false),(52,false),(42,true),(23,true),(53,false),(13,true),(71,false)],[2312,2108,985,1037,1114,1124,1035]⟩))
          (.leaf (⟨[(33,false),(43,true),(11,false),(15,false),(51,true),(24,false),(25,false),(52,false),(42,true)],[1428,946,1525]⟩)))
        (.fork 1
          (.leaf (⟨[(33,true),(51,true),(52,false),(42,true),(23,true),(44,false),(22,true),(71,false)],[1373,1371,1546]⟩))
          (.leaf (⟨[(52,false),(53,false),(44,false),(13,true),(71,false)],[2329,2324,2312,2108,2338,2339,1514,981,979,1078,1136,2341,1428,946,2340,1253,1396,948,2330,2246,836]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(26,true),(11,false),(15,false),(24,false),(25,false),(52,true),(23,true),(71,false)],[946,1458,1449]⟩))
          (.leaf (⟨[(5,false),(31,false),(32,false),(51,true),(25,false),(23,true),(53,false),(44,false),(71,false)],[2108,610,674,581]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(25,false),(53,false),(44,false),(13,true),(71,false)],[2324,2312,2342,993,2329,1514,981,979,1138,1114,2343,1373,1371,1542,2344,483,279,126]⟩))
          (.fork 1
            (.leaf (⟨[(24,true),(16,false),(52,true),(42,true),(23,true),(53,false),(44,false),(13,true)],[1471,985,1342]⟩))
            (.leaf (⟨[(53,false),(44,false),(13,true),(71,false)],[2312,2108,2324,2329,2342,993,2346,2345,1465,995,1362,1342,1039,1015,1100,2325,1393,1209,1294]⟩))))))

private def steps045 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(32,true),(33,true),(14,false),(52,false),(16,true),(11,true),(17,false),(23,true),(62,true)],[761,107,350]⟩))
          (.leaf (⟨[(5,false),(14,false),(52,false),(11,true),(25,true),(17,false),(44,false),(13,true),(71,false)],[834,342,69]⟩)))
        (.fork 1
          (.leaf (⟨[(33,true),(5,true),(51,true),(14,false),(16,true),(15,false),(11,true),(17,false),(23,true),(13,true),(71,false)],[107,2312,993,2108,1371,2348,1967]⟩))
          (.leaf (⟨[(24,false),(25,true),(23,true),(44,false),(13,true),(71,false)],[2347,2312,2108,1475,1005,1028,1087,1350,1348,993,997,1576,2349,107,354,595,2350,1558,960,895]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(25,true),(23,true),(44,false),(13,true),(71,false)],[2347,2312,2108,1475,1005,1558,1196,895]⟩))
          (.leaf (⟨[(25,true),(23,true),(44,false),(13,true),(71,false)],[2347,2312,2108,1475,1005,2351,1517,1576,981,983,1348,2352,1395,1439,1292]⟩)))
        (.fork 1
          (.leaf (⟨[(33,true),(23,true),(44,false),(13,true),(71,false)],[2347,2312,2108,1475,2353,1502,883,1439,1200,966,1087]⟩))
          (.leaf (⟨[(5,true),(16,false),(52,true),(43,true),(11,false),(24,true),(23,true),(22,true),(71,false)],[2108,593,485,140]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(15,true),(23,true),(44,false),(13,true),(71,false)],[2347,2312,2108,1475,1005,2354,1196,1558,2353,1502,1087,981,881,1052,1576,1021,2355,640,824,777]⟩))
          (.leaf (⟨[(5,false),(14,false),(52,false),(31,true),(16,true),(12,true),(17,false),(44,false),(71,false)],[834,342,183]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(44,false),(13,true),(71,false)],[2347,2312,2108,1005,1475,2353,1502,2354,1196,2356,1350,1348,1212,993,999,2357,593,365,692]⟩))
          (.leaf (⟨[(12,true),(5,true),(11,true),(52,false),(43,true),(16,true),(42,false),(44,false),(13,true),(71,false)],[2358,2347,2312,2108,887,1558,883,755,1502,718,418,67]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(52,false),(17,false),(15,false),(42,false),(44,false),(13,true),(71,false)],[2358,1108,1576,1348,1350,2347,2108,2359,1196,1200,755,765,186,604,63]⟩))
          (.leaf (⟨[(52,false),(17,false),(15,false),(42,false),(44,false),(13,true),(71,false)],[1348,1350,2358,2347,2312,1108,2360,834,63,71,604,342,281]⟩)))
        (.fork 1
          (.leaf (⟨[(5,false),(14,false),(11,true),(26,false),(43,true),(17,false),(16,true),(44,false)],[284,114,63]⟩))
          (.fork 1
            (.leaf (⟨[(12,false),(7,false),(5,true),(17,false),(42,false),(53,true),(44,false),(71,false)],[2108,1196,254,755]⟩))
            (.leaf (⟨[(17,false),(15,false),(42,false),(44,false),(13,true),(71,false)],[1350,2358,2347,2312,2108,1348,2361,1485,1106,1032,989,2362,275,300,863,2363,1241,887,1558]⟩))))))

private def steps046 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(4,false),(5,true),(52,true),(17,true),(16,true),(53,true),(44,false),(71,false)],[1281,211,718]⟩))
          (.leaf (⟨[(12,false),(51,false),(11,false),(24,false),(17,true),(42,false),(23,false),(13,true),(62,true)],[910,878,1205]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(12,true),(52,true),(17,true),(16,true),(44,false),(13,true),(71,false)],[2347,275,2365]⟩))
          (.leaf (⟨[(52,true),(15,false),(42,false),(44,false),(13,true),(71,false)],[2108,2312,2364,1037,1502,1350,2358,2347,1333,1113,1367,1500,2366,2367,480,86,79]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,false),(11,true),(26,false),(43,true),(52,false),(16,true),(44,false),(71,false)],[834,614,63]⟩))
          (.leaf (⟨[(15,false),(42,false),(44,false),(13,true),(71,false)],[2358,2347,2312,2108,1350,2364,1037,1502,2368,1576,1470,1065,1032,2369,111,2359,283,604,916,162,749]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(16,true),(52,false),(24,false),(17,true),(51,true),(15,true),(23,false),(53,true)],[335,321,576]⟩))
          (.leaf (⟨[(16,true),(17,true),(42,false),(44,false),(13,true),(71,false)],[2358,2108,2312,2370,1039,1480,1037,1500,1315,1502,2347,2371,834,614,67]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,false),(11,false),(4,true),(5,false),(16,false),(52,false),(25,true),(23,false),(22,true)],[922,210,391]⟩))
          (.leaf (⟨[(12,true),(25,true),(17,true),(51,true),(26,false),(23,false),(13,true),(71,false)],[2312,2108,1253,895,1444]⟩)))
        (.fork 1
          (.leaf (⟨[(5,false),(11,false),(12,false),(16,false),(52,false),(25,true),(23,false),(44,false),(22,true),(71,false)],[834,2373]⟩))
          (.leaf (⟨[(17,true),(42,false),(44,false),(13,true),(71,false)],[2358,2108,2312,2370,1039,1480,2347,1037,1502,1500,1315,2372,1122,2374,1218,1149,1444,889,2375,335,279,576]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(52,false),(42,false),(44,false),(13,true),(71,false)],[2376,2358,2108,2312,2370,1039,1480,2347,1108,1492,1130,2369,2359,321,2363]⟩))
          (.leaf (⟨[(42,false),(44,false),(13,true),(71,false)],[2358,2347,2312,2108,2370,1039,1480,2377,1365,1315,1122,1500,983]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(17,false),(25,true),(26,true),(16,false),(42,true),(53,true),(44,false),(62,true)],[819,623,314]⟩))
          (.fork 1
            (.leaf (⟨[(5,false),(11,false),(51,false),(15,false),(26,true),(16,false),(43,false),(14,false),(42,true),(62,true)],[276,86,531]⟩))
            (.leaf (⟨[(12,false),(17,true),(16,false),(44,false),(13,true),(71,false)],[2378,2108,2347,1323,2358,1122,1035,2312,1473,910,1218,1205]⟩))))))

private def steps047 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,false),(43,false),(44,false),(13,true),(71,false)],[2347,2108,2378,1323,2358,2312,1122,1039,1473,1035,1082,2380,819,623,2379,2381,1193,1203,726]⟩))
          (.leaf (⟨[(5,true),(17,true),(11,false),(52,true),(44,false),(13,true),(71,false)],[2378,2347,2108,1581,2382,1313,2358,275,347,2367,910,1205,1209,726]⟩)))
        (.fork 1
          (.leaf (⟨[(12,false),(4,false),(5,false),(17,true),(11,false),(51,false),(14,false),(23,false),(13,true),(62,true)],[910,158,1205]⟩))
          (.leaf (⟨[(17,true),(26,true),(52,true),(44,false),(13,true),(71,false)],[2378,2108,1035,2347,1581,2382,1313,1365,1323,2358,2312,2383,86,65,79,2384,1193,1203,726]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,false),(17,false),(11,false),(26,true),(51,false),(15,false),(14,false),(42,true),(44,false),(62,true)],[284,86,531]⟩))
          (.leaf (⟨[(12,true),(7,false),(4,false),(25,true),(42,true),(44,false),(22,true),(13,true),(62,true)],[1203,895,730]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(52,true),(44,false),(13,true),(71,false)],[2378,2347,2108,1581,2382,1313,1365,1323,2358,2312,1035,2385,1120,2386,275,623,2387,910,1220,1185]⟩))
          (.leaf (⟨[(52,true),(44,false),(13,true),(71,false)],[2378,2358,2347,2312,2108,1581,2382,1365,1313,2388,1106,1025,2383,504,94,299]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(16,true),(44,false),(13,true),(71,false)],[2389,2347,2108,2378,1323,2358,2312,1118,1492,1025,2369,1013,1120,819,1100,1023,473,813,604,2387,960,962,765]⟩))
          (.leaf (⟨[(12,false),(43,false),(17,true),(11,false),(51,false),(52,false),(14,false),(23,false),(13,true),(62,true)],[910,1156,1205]⟩)))
        (.fork 1
          (.leaf (⟨[(16,true),(44,false),(13,true),(71,false)],[2389,2347,2108,2378,1323,2358,2312,2390,1039,1473,1035,1360,1355,2391,1193,1203,1522,2314,604,734,65]⟩))
          (.leaf (⟨[(44,false),(13,true),(71,false)],[2312,2108,2347,2358,2378,1323,2392,1122,2382,1039,1473,1507,1082]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(26,true),(16,false),(42,true),(13,true),(71,false)],[2108,1035,2312,1039,2393,1475,1473,1082,1489,1080,1108,1037]⟩))
          (.leaf (⟨[(26,true),(16,false),(42,true),(13,true),(71,false)],[2393,2312,2108,1039,2394,2313,1362,1479]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(24,false),(25,true),(11,false),(16,false),(44,true),(22,true),(13,true),(62,true)],[1199,895,944]⟩))
          (.fork 1
            (.leaf (⟨[(12,false),(53,false),(16,false),(42,true),(13,true),(71,false)],[2312,2108,2393,2313,1479,1362,1027,987,1114,2395,1282,938,2258,521,297,62,1381]⟩))
            (.leaf (⟨[(53,false),(16,false),(42,true),(13,true),(71,false)],[2393,2312,2108,2313,1479,1362,987,1027,1114,2397,1199,895,1570]⟩))))))

private def steps048 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,false),(42,true),(13,true),(71,false)],[2312,2108,2395,2398,1323,1475,1122]⟩))
          (.leaf (⟨[(12,true),(25,true),(24,false),(23,false),(52,false),(44,true),(22,true),(13,true),(62,true)],[1199,895,1426]⟩)))
        (.fork 1
          (.leaf (⟨[(26,false),(53,true),(42,true),(13,true),(71,false)],[2312,2108,1475,1323,2399,2393,1337,1118,1025,1031,1120,2400,960,1276,1539]⟩))
          (.leaf (⟨[(53,true),(42,true),(13,true),(71,false)],[2399,2393,2312,2108,1337,2401,1039,1035,1067,1473,1074]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,false),(23,false),(24,true),(51,false),(11,false),(53,false),(44,true),(22,true)],[934,910,1407]⟩))
          (.leaf (⟨[(2,false),(35,false),(12,true),(52,true),(23,false),(25,false),(53,false),(16,true),(71,false)],[610,430,211]⟩)))
        (.fork 1
          (.leaf (⟨[(11,false),(25,false),(42,true),(13,true),(71,false)],[2402,2399,2393,2312,2108,1114,1327,1514,985,1037,1108,2150,2403,1203,2404,527,41,670]⟩))
          (.leaf (⟨[(25,false),(42,true),(13,true),(71,false)],[2393,2312,2108,2405,1027,1025,1031,1136]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(42,true),(13,true),(71,false)],[2393,2312,2108,2399,2402,2406,1069,1067,1023,1017,1102,995,1327,1360]⟩))
          (.leaf (⟨[(53,false),(15,false),(17,false),(24,false),(25,true),(13,true),(71,false)],[2407,1348,2393,2312,2108,1104,1479,997,1362,1102,1067]⟩)))
        (.fork 1
          (.leaf (⟨[(15,false),(17,false),(24,false),(25,true),(13,true),(71,false)],[2407,2393,2312,2108,1348,2408,1489,1495,1108,1360,1080,2400,1001,1057,960,962,1533,1561,1934,576,88,65]⟩))
          (.leaf (⟨[(17,false),(24,false),(25,true),(13,true),(71,false)],[2407,2393,2312,2108,2409,1027,1039,1500,1353,2396,960,970,1561]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(11,false),(15,true),(16,false),(24,false),(25,true),(44,true),(22,true),(13,true)],[1489,1325,1072]⟩))
          (.leaf (⟨[(15,true),(16,false),(24,false),(25,true),(42,false),(44,true),(22,true),(13,true),(62,true)],[1027,1039,2396,878,2411,1116,938,1377]⟩)))
        (.fork 1
          (.leaf (⟨[(51,true),(43,false),(26,true),(24,false),(25,true),(42,false),(44,true),(22,true),(62,true)],[1479,1519,1470]⟩))
          (.fork 1
            (.leaf (⟨[(24,false),(25,true),(13,true),(71,false)],[2407,2393,2312,2108,2410,1069,2412,1138,1065,2413,1578,1316,1007]⟩))
            (.leaf (⟨[(8,true),(51,false),(52,false),(24,true),(25,true),(42,false),(44,true),(22,true),(62,true)],[533,565,808]⟩))))))

private def steps049 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(16,false),(25,true),(13,true),(71,false)],[2108,2312,2414,1037,2393,1505,2200,312]⟩))
          (.leaf (⟨[(51,false),(8,true),(25,true),(13,true),(71,false)],[2393,2108,2414,1505,2407,2312,1578,2415,1489]⟩)))
        (.fork 1
          (.leaf (⟨[(16,false),(25,true),(13,true),(71,false)],[2393,2108,2414,1031,2312,2416,2417,1479,1477,1110]⟩))
          (.leaf (⟨[(8,true),(34,false),(33,false),(24,true),(25,true),(42,false),(44,true),(22,true),(62,true)],[533,565,680]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(51,true),(25,true),(13,true),(71,false)],[2108,2312,2414,1037,2393,1505,1031,2407,1479,1327,1477,1108,2150,1216,1199,895,2419,108,724,527]⟩))
          (.leaf (⟨[(25,true),(13,true),(71,false)],[2407,2393,2312,2108,2414,1505,1037,1348,2418,2420,1578,2417,1489,2213,856,1524,772,235]⟩)))
        (.fork 1
          (.leaf (⟨[(52,false),(53,true),(51,false),(34,true),(8,false),(24,true),(13,true),(71,false)],[2393,2108,1031,2421,2312,1037,150,1360,2213,856,1276,237]⟩))
          (.leaf (⟨[(53,true),(51,false),(34,true),(8,false),(24,true),(13,true),(71,false)],[2393,2108,1031,2421,2312,1037,150,2407,2422,1337,2119,861,833,1573,140,844,646,485]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(51,false),(34,true),(8,false),(24,true),(13,true),(71,false)],[2393,2108,1031,2421,2312,1037,150,2407,2423,1114,1112,816,273]⟩))
          (.leaf (⟨[(51,true),(17,false),(13,true),(71,false)],[2421,2393,2312,2108,1479,1327,1120]⟩)))
        (.fork 1
          (.leaf (⟨[(8,false),(24,true),(13,true),(71,false)],[2108,2312,1037,2425,2393,1031,2421,2407,150,2424,964,1407,1403,1424,1520,724,489]⟩))
          (.leaf (⟨[(34,false),(8,true),(51,false),(17,false),(11,false),(24,true),(25,false),(44,true),(22,true),(62,true)],[533,964,1407,1403,1424,646,507]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(23,true),(24,true),(13,true),(71,false)],[2312,2426,2393,507,2108,533,1037,2425,1031,2421,2407,646,648,1403,871,966]⟩))
          (.leaf (⟨[(33,true),(24,true),(13,true),(71,false)],[2393,2108,1031,2421,2312,1199,1407,966]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(13,true),(71,false)],[2421,2407,2393,2312,2108,1031,1037,2425,2426,533,541,2427,2429,2428,1108,1468,1120,2150,1165,644]⟩))
          (.fork 1
            (.leaf (⟨[(51,false),(33,false),(11,false),(23,false),(13,true),(71,false)],[2421,2430,1458,2407,2393,1514,910,1171,1374,912,1175]⟩))
            (.leaf (⟨[(33,false),(11,false),(23,false),(13,true),(71,false)],[2430,2421,2393,2108,2431,1327,1114,918,912,1171]⟩))))))

private def steps050 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(23,false),(13,true),(71,false)],[2430,2421,2407,2393,2108,2432,1199,878,966,1205,1207,1136]⟩))
          (.leaf (⟨[(33,true),(23,false),(13,true),(71,false)],[2430,2421,2312,2108,2393,2433,1027,1136,2407,1199,916,950,1265,1561,1078,1573,1772,523,743,610]⟩)))
        (.fork 1
          (.leaf (⟨[(23,false),(13,true),(71,false)],[2430,2421,2393,2312,2108,2433,1027,2434,1458,899,948,950,1235]⟩))
          (.leaf (⟨[(6,true),(13,true),(71,false)],[2407,2430,2108,2312,2421,2435,2393,1479,1514,1005,1136,1039,1500,1003,849,523,142]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,false),(13,true),(71,false)],[2312,2393,2108,2435,1479,2430,2421,1514,1005,1136,1039,1512,1100,2436,634,273,2407,1500,279,1458,648,1389]⟩))
          (.leaf (⟨[(13,true),(71,false)],[2108,2312,2393,2421,2430,2435,1479,1514,1005,1003,1136,2437,1199,1211,966]⟩)))
        (.fork 1
          (.leaf (⟨[(17,false),(11,false),(33,true),(23,true),(25,false),(24,false),(22,true),(44,true),(71,false)],[2438,2108,1479,1514,1475,1016,1040,1136,1433,1401,1353,2001,359,233,188]⟩))
          (.leaf (⟨[(11,false),(35,false),(33,true),(23,true),(25,false),(24,false),(22,true),(44,true),(71,false)],[2438,2108,1479,1514,1475,1016,966,1259,2439,1311,1430,1398,1391,1058,1512,2133,596,460,497]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(33,true),(23,true),(25,false),(24,false),(22,true),(44,true),(71,false)],[2438,2108,1479,1514,1475,1016,2440,1027,1001,1136,1018,1078,1311,1071,1430,2133,596,460,497]⟩))
          (.leaf (⟨[(35,true),(23,true),(25,false),(24,false),(22,true),(44,true),(71,false)],[2438,2108,1479,1514,1475,1016,1389,1387,1430,1148,1309]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(25,false),(71,false),(24,false),(22,true),(44,true)],[2442,1458,2441]⟩))
          (.leaf (⟨[(53,true),(35,false),(33,true),(25,false),(24,false),(22,true),(44,true),(71,false)],[2443,1446,2438,2108,1539,984,1001,1259,966]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(33,true),(25,false),(24,false),(22,true),(44,true),(71,false)],[2443,2438,2108,1446,2444,1514,1450,1535,1174,1230,1245]⟩))
          (.leaf (⟨[(32,true),(51,true),(35,true),(33,true),(23,false),(25,false),(24,false),(44,true),(71,false)],[2438,2108,1537,1535,1016,984,1398,1245]⟩)))
        (.fork 1
          (.leaf (⟨[(14,true),(32,false),(51,true),(53,false),(35,true),(33,true),(23,false),(22,true),(71,false)],[2438,2108,1263,1269,940,1172,1401]⟩))
          (.fork 1
            (.leaf (⟨[(53,false),(33,true),(25,false),(24,false),(22,true),(44,true),(71,false)],[2445,2443,2438,2108,1514,2446,2447,984,1114,1120,1025]⟩))
            (.leaf (⟨[(14,false),(53,true),(35,true),(33,true),(23,false),(25,false),(24,false),(22,true),(71,false)],[2438,2108,984,996,1120,1405,1581,1025,1118]⟩))))))

private def steps051 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,true),(25,false),(24,false),(22,true),(44,true),(71,false)],[2443,2108,2445,2448,2449,1259,1271,916,1265,1136]⟩))
          (.leaf (⟨[(14,true),(53,true),(25,false),(24,false),(22,true),(44,true),(71,false)],[2450,1458,2443,2438,2108,1001,876,1169,948,1295,1343,1186,1426,1365]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(33,false),(23,false),(25,false),(24,false),(22,true),(71,false)],[1458,2438,2108,984,996,1120,1563,1025,1355,944]⟩))
          (.leaf (⟨[(8,false),(17,false),(15,true),(52,true),(11,false),(16,true),(23,false),(24,false)],[138,118,323]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(25,false),(24,false),(22,true),(44,true),(71,false)],[2450,2443,2452,1458,2108,2451,1514,1263,948,2438,876,1535,1428,916,1367,2453,863,393,606]⟩))
          (.leaf (⟨[(8,true),(32,true),(43,true),(17,true),(15,false),(16,true),(14,true),(33,false),(13,false)],[313,225,166]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(24,false),(22,true),(44,true),(71,false)],[2438,2108,2443,2450,1458,2452,2451,1514,1263,948,2454,1027,977,1095,1136,1018,916,2455,536,616,673]⟩))
          (.leaf (⟨[(33,false),(7,true),(2,true),(14,false),(17,false),(15,false),(11,true),(23,false),(24,false),(71,false)],[1304,918,25]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,false),(16,true),(11,true),(23,false),(24,false),(22,true),(44,true),(71,false)],[2456,1069,2108,1027,1104,1489,1360,2438,1001,984,1473,132,626,71,2457,1533,1393,724]⟩))
          (.leaf (⟨[(16,true),(11,true),(23,false),(24,false),(22,true),(44,true),(71,false)],[2108,1027,2456,2438,1069,1104,1489,1001,1360,984,1473,2458,521,825,614]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(23,false),(24,false),(22,true),(44,true),(71,false)],[2456,2108,1027,2459,1138,1080,1489,1519,1362]⟩))
          (.leaf (⟨[(8,true),(14,true),(15,true),(53,true),(16,false),(11,false),(25,true),(24,false),(22,true),(44,true)],[565,337,126]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,true),(16,false),(23,false),(24,false),(22,true),(44,true),(71,false)],[2460,2438,2456,1110,1489,990,1080,1072,2108,1473,984,2461,140,523,553,576]⟩))
          (.leaf (⟨[(16,false),(23,false),(24,false),(22,true),(44,true),(71,false)],[2460,2456,2108,1110,1489,1108,1072,1080,2462,1118,1329,2461,536,823,2373,1261,1169,1410]⟩)))
        (.fork 1
          (.leaf (⟨[(23,false),(24,false),(22,true),(44,true),(71,false)],[2456,2438,2108,2460,2463,1069,1108,1489,1104,1141,1353,1058]⟩))
          (.fork 1
            (.leaf (⟨[(16,true),(11,false),(24,false),(22,true),(44,true),(71,false)],[2108,2464,1479,2456,2438,1069,1088,1475,1489,1040,1360,1141]⟩))
            (.leaf (⟨[(31,false),(6,true),(5,false),(14,false),(17,true),(15,true),(53,false),(13,false)],[1174,152,247]⟩))))))

private def steps052 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,true),(43,true),(15,true),(11,false),(51,false),(23,true),(25,true),(24,false),(44,true),(62,true)],[1195,1383,914]⟩))
          (.leaf (⟨[(5,false),(31,false),(14,false),(17,true),(15,true),(53,false),(11,false),(24,false),(13,false)],[92,2466]⟩)))
        (.fork 1
          (.leaf (⟨[(11,false),(24,false),(22,true),(44,true),(71,false)],[2108,2464,1479,2456,2438,2465,1072,1489,1362,1088,1011,1334,2467,2468,507,485,584]⟩))
          (.leaf (⟨[(16,false),(24,false),(22,true),(44,true),(71,false)],[2108,2469,1027,2464,1479,2456,2438,1362,1475,1489,1312]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(53,false),(52,true),(16,true),(11,true),(51,false),(23,true),(24,false),(22,true),(44,true)],[507,99,584]⟩))
          (.leaf (⟨[(31,false),(43,false),(53,false),(52,true),(17,false),(11,true),(25,true),(71,false)],[2438,1172,1216,927]⟩)))
        (.fork 1
          (.leaf (⟨[(43,false),(24,false),(22,true),(44,true),(71,false)],[2456,2108,2464,1479,2469,1027,2470,1069,1360,1489,2471,334,332,2438,2472,885,709,1186]⟩))
          (.leaf (⟨[(24,false),(22,true),(44,true),(71,false)],[2438,2108,2456,2464,1479,2469,1027,2470,1069,1360,1489,2471,282,489,2473,342,999]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(53,false),(15,false),(16,true),(25,true),(22,true),(44,true),(71,false)],[1069,2474,2108,1505,2438,1332,2472,1403,885,2131]⟩))
          (.leaf (⟨[(5,false),(23,false),(11,false),(51,false),(15,false),(24,true),(44,true),(71,false)],[2438,2108,44,86,527]⟩)))
        (.fork 1
          (.leaf (⟨[(53,false),(15,false),(16,true),(25,true),(22,true),(44,true),(71,false)],[1069,2474,2108,1505,1348,2438,1332,1334,1465,2475,2150,1172,1228,1216,931,2476,491,219,310]⟩))
          (.leaf (⟨[(15,false),(16,true),(25,true),(22,true),(44,true),(71,false)],[1069,2474,2477,1489,1477,1360]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,true),(25,true),(22,true),(44,true),(71,false)],[2474,2108,1505,2438,2478,1027,1141,1058]⟩))
          (.leaf (⟨[(53,true),(15,true),(25,true),(22,true),(44,true),(71,false)],[2474,1045,2108,1027,2479,2438,1489,1477,1108,1312,1475]⟩)))
        (.fork 1
          (.leaf (⟨[(15,true),(25,true),(22,true),(44,true),(71,false)],[2479,2474,2108,1505,2438,1027,1058,2480,1110,1334,1099]⟩))
          (.fork 1
            (.leaf (⟨[(53,false),(11,false),(25,true),(22,true),(44,true),(71,false)],[2481,2479,2108,1362,1110,1479]⟩))
            (.leaf (⟨[(53,true),(15,false),(43,false),(25,true),(24,true),(22,true),(44,true),(13,false)],[1489,1477,1314]⟩))))))

private def steps053 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,false),(52,false),(26,false),(16,false),(24,true),(44,true),(71,false)],[2438,2108,274,614,527]⟩))
          (.leaf (⟨[(5,true),(42,false),(51,true),(15,false),(16,false),(25,true),(24,true),(44,true),(62,true)],[823,573,288]⟩)))
        (.fork 1
          (.leaf (⟨[(34,true),(4,true),(5,false),(26,false),(23,false),(25,true),(24,true),(22,true),(62,true)],[1461,391,438]⟩))
          (.leaf (⟨[(25,true),(22,true),(44,true),(71,false)],[2474,2438,2108,1505,2479,2481,2483,1362,1334,2482,1479,977,1095,2485,830,2486,1186,1444,913]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,false),(26,false),(16,false),(51,true),(22,true),(44,true),(71,false)],[2108,1479,2487,2474,618,616,2484,863]⟩))
          (.leaf (⟨[(34,false),(52,false),(26,false),(42,false),(16,false),(23,false),(24,true),(22,true),(44,true),(13,false)],[1448,1184,1407]⟩)))
        (.fork 1
          (.leaf (⟨[(14,true),(16,false),(51,true),(11,true),(15,false),(22,true),(44,true),(71,false)],[2474,1477,2108,1479,2487,1128,1029,2438,1095,2488,823,93,308,288,290,863,2489,1561,1221,168]⟩))
          (.leaf (⟨[(7,true),(26,true),(43,true),(16,false),(15,false),(24,true),(22,true),(71,false)],[567,517,352]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,false),(51,true),(11,true),(15,false),(22,true),(44,true),(71,false)],[2474,1477,2108,1479,2438,2490,1334,1122,1583,2491,348,272,533]⟩))
          (.leaf (⟨[(7,false),(14,false),(52,false),(53,false),(23,false),(25,false),(24,true),(22,true),(71,false)],[2438,2108,624,272,533]⟩)))
        (.fork 1
          (.leaf (⟨[(34,true),(6,false),(4,false),(17,true),(43,true),(16,true),(11,true),(24,true),(44,true),(13,false)],[945,1221,168]⟩))
          (.leaf (⟨[(14,false),(51,true),(11,true),(15,false),(22,true),(44,true),(71,false)],[2474,2492,1073,1477,2108,1479,2487,2438,1334,1120,1071,2493,315,127,2494,1448,1246,1407]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,true),(4,false),(6,false),(11,true),(24,true),(22,true),(44,true),(13,false)],[1407,899,168]⟩))
          (.leaf (⟨[(7,true),(14,true),(16,true),(51,true),(11,true),(22,true),(44,true),(71,false)],[2108,1479,2487,2474,2438,127,71,2496,1446,915,913,168]⟩)))
        (.fork 1
          (.leaf (⟨[(51,true),(11,true),(15,false),(22,true),(44,true),(71,false)],[2487,2474,2438,2108,1479,1477,2492,1073,2495,1095,2497,624,533,541,310,2496,292,2494,1448]⟩))
          (.fork 1
            (.leaf (⟨[(35,false),(43,true),(26,false),(53,true),(2,false),(7,false),(23,false),(25,false),(44,true),(71,false)],[1446,464,1551]⟩))
            (.leaf (⟨[(7,false),(23,false),(51,false),(11,true),(22,true),(44,true),(71,false)],[2487,2474,2438,2108,578,541,523,616,624,827,93,599,1468,2499,1407,1403,1150]⟩))))))

private def steps054 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,false),(16,true),(11,true),(15,false),(22,true),(44,true),(71,false)],[2498,2487,2474,2438,2108,2500,127,71,266,264,2496,1091,1446,1260,219]⟩))
          (.leaf (⟨[(7,true),(23,true),(16,true),(51,false),(11,true),(15,false),(22,true),(13,false)],[71,107,266]⟩)))
        (.fork 1
          (.leaf (⟨[(35,false),(26,false),(8,false),(2,false),(5,false),(7,false),(16,true),(51,false),(11,true),(24,true)],[464,764,945]⟩))
          (.leaf (⟨[(5,false),(16,true),(11,true),(15,false),(22,true),(44,true),(71,false)],[2438,2498,2501,2502,2487,2474,2108,266,527,533,610,332,1091,278,1071,2503,1407,1403,1150]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,true),(14,false),(51,false),(22,true),(44,true),(71,false)],[2474,2438,2108,1407,1403,1150]⟩))
          (.leaf (⟨[(4,true),(5,true),(7,false),(23,true),(16,true),(51,false),(11,true),(22,true),(44,true),(71,false)],[2474,2438,2108,505,527,47,2505,464,945,885,1150]⟩)))
        (.fork 1
          (.leaf (⟨[(16,true),(11,true),(15,false),(22,true),(44,true),(71,false)],[2498,2474,2438,2108,2501,2502,2504,507,2506,310,1029,1097,808,816,2505,1117,99,464,704,945]⟩))
          (.leaf (⟨[(11,true),(15,false),(22,true),(44,true),(71,false)],[2487,2474,2438,2108,2498,2507,1082,1362,1091,1475,2505,1312,1316,1306,1290,1485,1561,2133,974,468,308,7]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,true),(51,false),(15,false),(22,true),(44,true),(71,false)],[2438,2508,2487,2474,1074,2150,888,1148,2108,527,533,86,2,140,661,367,215,996]⟩))
          (.leaf (⟨[(14,false),(31,false),(52,true),(51,false),(11,false),(25,false),(71,false)],[2438,888,2108,1114,1150,1573]⟩)))
        (.fork 1
          (.leaf (⟨[(51,false),(15,false),(22,true),(44,true),(71,false)],[2508,2487,2474,2438,1074,2150,1148,888,2509,266,68,2510,217,966,890,1549]⟩))
          (.leaf (⟨[(52,true),(34,true),(15,false),(22,true),(44,true),(71,false)],[2511,2108,2508,1479,2474,1477,1110,2487,1114,1245,908,1535,2438,1367,1583,1575,890,2404,1839,523,164]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,true),(15,false),(22,true),(44,true),(71,false)],[2508,2108,2511,1479,2474,1477,1110,2487,1114,2438,1245,908,1535,2512,1112,990,1101,2455,626,900,80,731]⟩))
          (.leaf (⟨[(15,false),(22,true),(44,true),(71,false)],[2487,2474,2108,2508,2511,1479,1477,2513,1450,946,1407]⟩)))
        (.fork 1
          (.leaf (⟨[(51,true),(22,true),(44,true),(71,false)],[2474,2514,1045,2108,1027,2487,2438,1479,1477,1128,1108,1021,2150,890,888,1243]⟩))
          (.fork 1
            (.leaf (⟨[(53,false),(34,true),(22,true),(44,true),(71,false)],[2515,2474,2514,1045,2108,1027,2487,2438,1114,1112,1320,1247,987,910,1128,1201,2404,527,121,68]⟩))
            (.leaf (⟨[(23,false),(53,true),(22,true),(44,true),(71,false)],[2515,2474,2514,1045,2108,1027,2487,2438,978,1120,1331]⟩))))))

private def steps055 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,true),(34,true),(22,true),(44,true),(71,false)],[2516,2108,2517,1475,2515,2474,2514,1045,1027,2438,1021,1561,1312,2150,2355,646,527,833,142]⟩))
          (.leaf (⟨[(34,true),(22,true),(44,true),(71,false)],[2515,2474,2514,1045,2108,1027,2487,2438,2516,2517,1475,2518,1064,1099,2505,1316,966,1268,1081,1195,1955,359,233,188]⟩)))
        (.fork 1
          (.leaf (⟨[(22,true),(44,true),(71,false)],[2438,2108,2474,2487,2514,1027,1045,2519,888,964,1403]⟩))
          (.leaf (⟨[(51,false),(31,true),(43,true),(25,true),(15,true),(11,false),(44,true),(71,false)],[2108,2438,2520,1353,1062,1507,1505,2467,978]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(34,false),(15,true),(11,false),(44,true),(71,false)],[2520,2438,2108,1060,1048,1228,1353,1062,1423,2521,1583,1535,1298]⟩))
          (.leaf (⟨[(31,true),(34,false),(15,true),(11,false),(44,true),(71,false)],[2522,2520,2438,2108,1195,1213,894,886,882,1505]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(15,true),(11,false),(44,true),(71,false)],[2520,2438,2108,2523,1412,884,888,1141]⟩))
          (.leaf (⟨[(16,true),(25,true),(15,true),(11,false),(44,true),(71,false)],[2438,2108,1141,1353,1058]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,true),(31,false),(15,true),(11,false),(44,true),(71,false)],[2524,2520,2438,2108,2525,1062,1230,1463,1461,876]⟩))
          (.leaf (⟨[(31,false),(15,true),(11,false),(44,true),(71,false)],[2524,2520,2438,2108,2526,1414,1309,1062,892,1201,963,1016]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(15,true),(11,false),(44,true),(71,false)],[2108,2527,1195,2520,2438,1060,966,1213,1215,874]⟩))
          (.leaf (⟨[(15,true),(11,false),(44,true),(71,false)],[2520,2438,2524,2527,2528,2525,1421,1062]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,false),(34,false),(16,false),(15,false),(11,false),(22,false),(71,false)],[2438,1062,1048,886,1020,1186,961]⟩))
          (.leaf (⟨[(7,true),(24,false),(26,true),(25,true),(11,false),(44,true),(71,false)],[2438,2108,637,563,56]⟩)))
        (.fork 1
          (.leaf (⟨[(51,true),(3,false),(7,false),(33,true),(35,false),(43,true),(31,true),(44,true),(62,true)],[1583,1533,780]⟩))
          (.fork 1
            (.leaf (⟨[(16,false),(31,true),(25,true),(11,false),(44,true),(71,false)],[2529,2520,2438,2108,1062,1421,2530,1505,1423,944,2531,64,549,399,2532,982,1362,1169,260]⟩))
            (.leaf (⟨[(51,false),(35,false),(52,false),(7,false),(24,false),(34,false),(26,true),(16,true),(25,true),(15,false),(22,false),(71,false)],[2438,982,1360,568,1127,115,790]⟩))))))

private def steps056 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(33,true),(51,true),(35,false),(43,true),(7,false),(24,false),(31,true),(11,false),(44,true),(71,false)],[2438,2108,2532,695,691,56]⟩))
          (.leaf (⟨[(43,true),(24,false),(26,true),(31,true),(25,true),(11,false),(44,true),(71,false)],[2533,2438,2529,2520,2158,2531,1421,2108,1507,1423,2534,1535,2535,1152,786,952,440,115]⟩)))
        (.fork 1
          (.leaf (⟨[(24,false),(26,true),(31,true),(25,true),(11,false),(44,true),(71,false)],[1421,2533,2529,2520,2438,2531,2158,2536,886,60,990,988,929,975,103,786]⟩))
          (.leaf (⟨[(24,true),(16,true),(25,true),(11,false),(44,true),(71,false)],[2520,2108,1505,1143,1048]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,true),(25,true),(11,false),(44,true),(71,false)],[2529,2520,2438,2108,2533,2538,2158,2537,1058,1118,1512,1343,1317,1167,1040,1440,938,1239,2535,183,357,56]⟩))
          (.leaf (⟨[(26,false),(31,false),(11,false),(44,true),(71,false)],[2529,2520,872,2438,2108,1058,1412,1561]⟩)))
        (.fork 1
          (.leaf (⟨[(16,true),(25,true),(11,false),(44,true),(71,false)],[2529,2520,2539,872,2108,2540,1463,2438,2538,2158,880,2531,975,380,1378,1162,103,13,782]⟩))
          (.leaf (⟨[(25,true),(11,false),(44,true),(71,false)],[2529,2520,2108,2539,872,2540,1463,2541,884]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,false),(26,true),(11,false),(44,true),(71,false)],[2438,2520,2542,1060,2529,2108,872,888,1561,1018,890,961]⟩))
          (.leaf (⟨[(34,true),(26,true),(11,false),(44,true),(71,false)],[2543,2438,2520,2542,1060,2529,2108,1237,1022,1193,966,1563,1411,1018]⟩)))
        (.fork 1
          (.leaf (⟨[(26,true),(11,false),(44,true),(71,false)],[2438,2520,2542,1060,2529,2108,2543,2544,946,894,1409,1193,1018,1016,1225,2158,1074,2535,183,357,56]⟩))
          (.leaf (⟨[(24,false),(31,true),(26,false),(25,false),(15,false),(11,false),(22,false),(71,false)],[2438,1060,1062,1058,1239,2158,1078,1454,1167]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(44,true),(71,false)],[2520,2438,2108,2529,2542,1060,2545,1062,1058,2540,1239,2546,2150,1074,1454,1535]⟩))
          (.leaf (⟨[(52,false),(35,false),(24,true),(33,true),(26,false),(25,false),(11,true),(22,false),(13,false)],[994,1454,913]⟩)))
        (.fork 1
          (.leaf (⟨[(8,false),(35,false),(42,false),(34,false),(26,false),(17,true),(25,false),(11,true),(22,false),(62,true)],[542,460,131]⟩))
          (.fork 1
            (.leaf (⟨[(32,true),(26,true),(25,true),(23,true),(12,true),(11,false),(7,false),(3,false),(2,false)],[941,142,34,1447]⟩))
            (.leaf (⟨[(26,true),(14,true),(17,true),(13,true),(15,true),(23,true),(5,false),(4,false)],[1107,1099,1009,822]⟩))))))

private def steps057 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(26,true),(12,false),(71,true),(23,true),(8,false),(7,false),(5,false)],[260,228,1123]⟩))
          (.leaf (⟨[(12,true),(71,true),(25,true),(23,false),(11,true),(8,false),(5,false),(3,false),(2,false)],[967,430,428,438,939]⟩)))
        (.fork 1
          (.leaf (⟨[(71,true),(25,true),(23,false),(11,true),(8,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[2553,12,1115,498,600,430,500,1055,2496]⟩))
          (.leaf (⟨[(26,true),(14,true),(12,true),(13,true),(15,true),(11,false),(23,true),(5,false),(4,false),(3,false),(2,false)],[2551,943,34]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(71,true),(25,false),(23,true),(7,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[124,68,30,104,2555,636,562,1199,1303,1347,682]⟩))
          (.leaf (⟨[(26,true),(12,true),(11,true),(71,true),(25,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[971,390,442,384,420,875,1385,903,826]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(71,true),(25,false),(23,true),(7,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[2556,2557,470,622,935]⟩))
          (.leaf (⟨[(71,true),(25,false),(2,false),(23,true),(7,false),(6,false),(5,false),(4,false),(3,false)],[2556,2558,28,1111,622,222,1123,1131,208]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(23,true),(2,false),(3,false),(7,false),(6,false),(5,false),(4,false)],[2559,2438,462,610,310,68,933,935,156]⟩))
          (.leaf (⟨[(26,true),(12,true),(71,true),(11,false),(25,true),(23,true),(7,false),(3,false),(2,false)],[2550,10,931,1123,26]⟩)))
        (.fork 1
          (.leaf (⟨[(14,true),(53,true),(12,true),(71,true),(11,false),(25,true),(23,true),(7,false),(6,false),(3,false),(2,false)],[2561,931,1121,26,134,929,1363,746]⟩))
          (.leaf (⟨[(53,true),(12,true),(71,true),(11,false),(25,true),(23,true),(7,false),(6,false),(5,false),(3,false),(2,false)],[2562,92,84,1515]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(71,true),(11,false),(25,true),(23,true),(7,false),(6,false),(5,false),(3,false),(2,false)],[2561,2563,110,434,612,1277]⟩))
          (.leaf (⟨[(12,false),(11,false),(23,true),(7,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[2560,0,24,8,16,6,22,1377,1375,1425,808]⟩)))
        (.fork 1
          (.leaf (⟨[(11,false),(23,true),(7,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[2560,2565,2564,2438,2547,56,48,2,718,1399]⟩))
          (.fork 1
            (.leaf (⟨[(34,false),(35,false),(71,true),(11,true),(25,true),(23,true),(7,false),(5,false),(3,false)],[790,1111,1115,214]⟩))
            (.leaf (⟨[(12,true),(71,true),(11,true),(25,true),(23,true),(7,false),(5,false),(4,false),(3,false),(2,false)],[967,2567,931,923,971,114,612,272,402,1005]⟩))))))

private def steps058 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(12,false),(71,true),(11,true),(25,true),(23,true),(7,false),(6,false),(5,false),(4,false),(3,false)],[1111,1115,210,238,182,174,326,1523]⟩))
          (.leaf (⟨[(12,false),(71,true),(3,false),(11,true),(25,true),(23,true),(7,false),(6,false),(5,false),(4,false)],[2569,222,1109,1121,208]⟩)))
        (.fork 1
          (.leaf (⟨[(71,true),(23,true),(7,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[2566,2560,2568,2570]⟩))
          (.leaf (⟨[(23,true),(7,false),(2,false),(6,false),(5,false),(4,false),(3,false)],[2566,2571,2108,2438,310,1085,266,858,1087]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(11,false),(23,false),(7,false),(6,false),(5,false),(3,false)],[94,106,424,426,578,1251]⟩))
          (.leaf (⟨[(32,false),(12,true),(15,true),(23,false),(6,false),(4,false),(3,false),(2,false)],[362,366,412,881]⟩)))
        (.fork 1
          (.leaf (⟨[(11,false),(7,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[2572,106,44,94,14,2438,2573,2574,1279,110,498,430,1061,1351,1275,472]⟩))
          (.leaf (⟨[(25,false),(71,true),(23,false),(7,false),(6,false),(5,false),(4,false),(3,false)],[424,426,578,492,1565,1525,594,512,698,1443]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(25,true),(71,true),(11,true),(23,false),(7,false),(5,false),(3,false),(2,false)],[967,430,438,971,939,416]⟩))
          (.leaf (⟨[(71,true),(7,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[2575,2572,2576,2577,12,1115,498,222,1055,1053,172]⟩)))
        (.fork 1
          (.leaf (⟨[(7,false),(6,false),(2,false),(3,false),(5,false),(4,false)],[2572,2575,2578,2108,2438,606,618,310,42,1095,1091,266,406,412,1273]⟩))
          (.leaf (⟨[(32,false),(53,true),(12,true),(25,false),(11,false),(71,true),(5,false),(3,false),(2,false)],[420,10,1283]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(12,true),(25,false),(11,false),(71,true),(5,false),(4,false),(3,false),(2,false)],[2580,1279,62,66,102,1335]⟩))
          (.leaf (⟨[(32,false),(17,true),(53,false),(25,false),(11,false),(23,true),(4,false),(3,false),(2,false)],[434,422,10,666,1131,1341,62]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(25,false),(11,false),(71,true),(23,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2579,2581,110,2582,941,1277,502,598,588,98,608,1369,871,917,1253,261,1206]⟩))
          (.fork 1
            (.leaf (⟨[(25,false),(11,false),(2,false),(71,true),(23,true),(6,false),(5,false),(4,false),(3,false)],[2583,0,8,16,6,22,28,1375,1371,50,570,1249]⟩))
            (.leaf (⟨[(32,false),(53,true),(12,true),(25,true),(11,false),(71,true),(23,true),(5,false),(4,false),(3,false),(2,false)],[10,1121,1283,34,74,26,660,1225]⟩))))))

private def steps059 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,true),(12,true),(25,true),(11,false),(71,true),(23,true),(5,false),(3,false),(2,false)],[1447,929,34,98,1277]⟩))
          (.leaf (⟨[(12,true),(25,true),(11,false),(71,true),(23,true),(5,false),(4,false),(3,false),(2,false)],[2586,10,2585,1121,110]⟩)))
        (.fork 1
          (.leaf (⟨[(11,false),(71,true),(2,false),(3,false),(23,true),(6,false),(5,false),(4,false)],[2584,2587,0,8,16,6,1377,1383,1371,810]⟩))
          (.leaf (⟨[(53,true),(26,false),(12,true),(25,false),(11,true),(71,true),(23,true),(6,false),(5,false),(3,false),(2,false)],[935,1111,432,458,122,917]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(12,true),(2,false),(25,false),(11,true),(71,true),(23,true),(6,false),(5,false),(3,false)],[2589,588,434,598,915]⟩))
          (.leaf (⟨[(12,true),(25,false),(71,true),(23,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2588,2557,2590]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(71,true),(23,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2588,2591,28,1111,222,1109,490,574,570,422,1051,1369,664]⟩))
          (.leaf (⟨[(53,true),(12,true),(25,true),(11,true),(71,true),(23,true),(5,false),(4,false),(3,false),(2,false)],[967,1111,1115,276,214,226,1053,891,971,398]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(71,true),(23,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2592,2588,967,2593,756,766,911]⟩))
          (.leaf (⟨[(53,true),(12,false),(25,true),(11,true),(71,true),(23,true),(7,true),(5,false),(4,false),(3,false)],[1111,625,1115,210,174,158,228,1541]⟩)))
        (.fork 1
          (.leaf (⟨[(12,false),(25,true),(3,false),(11,true),(71,true),(23,true),(7,true),(5,false),(4,false)],[2595,222,1121,151,220]⟩))
          (.leaf (⟨[(71,true),(23,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2579,2588,2592,2594,2596]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(71,false),(6,false),(5,false),(4,false),(3,false),(2,false)],[2438,2547,56,2,834,2150]⟩))
          (.leaf (⟨[(25,false),(11,true),(71,false),(23,true),(5,false),(4,false),(3,false),(2,false)],[2438,462,550,610,2520,935,4]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(12,true),(25,true),(11,true),(71,false),(23,true),(7,true),(6,false),(4,false),(3,false)],[2438,2108,935,625,1087,722,190,304,1053]⟩))
          (.fork 1
            (.leaf (⟨[(12,true),(25,true),(11,true),(71,false),(23,true),(7,true),(6,false),(5,false),(4,false),(3,false)],[2438,2600,778,282,965,923,782]⟩))
            (.leaf (⟨[(23,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2579,2597,2438,2598,2599,2601,160,4,156,168,1373]⟩))))))

private def steps060 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(11,false),(71,true),(23,false),(5,false),(4,false),(3,false),(2,false)],[14,44,426,2581,1223,498]⟩))
          (.leaf (⟨[(53,true),(32,true),(12,true),(13,true),(11,false),(71,true),(5,false),(4,false),(2,false)],[1171,1279,74,98,1277]⟩)))
        (.fork 1
          (.leaf (⟨[(11,false),(71,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2602,44,94,14,2574,2603,2604,110,498,582,1277,1061,1223,1195,1378]⟩))
          (.leaf (⟨[(25,false),(12,true),(71,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2605,2602,426,492,2557,887,594,476,366,1565]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(71,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2605,2602,2579,2606,2554,967,151,430,226,1115]⟩))
          (.leaf (⟨[(53,true),(16,true),(43,true),(14,true),(12,false),(71,true),(7,true),(3,false)],[1335,349,1343,184]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(71,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2602,2607,12,2605,2579,426,492,28,2608,498,430,1051,1235,4]⟩))
          (.leaf (⟨[(71,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2602,2579,2605,2607,12,2609,2554,1115,151,222]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(12,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2610,2438,2602,2579,616,462,66,261]⟩))
          (.leaf (⟨[(53,true),(12,true),(14,true),(11,true),(62,true),(23,false),(5,false),(3,false)],[1259,1091,414]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(6,false),(5,false),(4,false),(3,false),(2,false)],[2602,2610,2438,42,2598,2108,2611,2612,778,430,282,965]⟩))
          (.leaf (⟨[(6,false),(5,false),(2,false),(4,false),(3,false)],[2610,2108,2438,2598,2613,160,4,2520,1025,186]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,false),(23,true),(12,true),(71,true),(5,false),(4,false),(3,false),(2,false)],[2614,2587,2581,110,2582,1277,941,98,608,622,251,263,357,1572]⟩))
          (.leaf (⟨[(53,true),(25,false),(23,true),(12,true),(71,true),(5,false),(4,false),(3,false),(2,false)],[2615,935,1111,66,1003,394,672,871]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(13,true),(25,false),(23,true),(12,true),(5,false),(4,false),(3,false),(2,false)],[390,420,871]⟩))
          (.fork 1
            (.leaf (⟨[(13,true),(25,false),(11,true),(23,true),(12,true),(5,false),(4,false),(3,false),(2,false)],[2617,923,490,422,871]⟩))
            (.leaf (⟨[(25,false),(23,true),(12,true),(71,true),(5,false),(4,false),(3,false),(2,false)],[2615,2614,2616,2618,66,282,1109,490,608,1049,139,353,1018]⟩))))))

private def steps061 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(12,true),(71,true),(5,false),(4,false),(3,false),(2,false)],[2614,2615,2619,2568,967,2593,125,579,670,266,891,867,889,1055,1550]⟩))
          (.leaf (⟨[(32,false),(25,true),(13,true),(11,false),(23,false),(71,true),(4,false),(3,false),(2,false)],[362,366,1415,1061,34]⟩)))
        (.fork 1
          (.leaf (⟨[(11,false),(12,true),(71,true),(5,false),(4,false),(3,false),(2,false)],[2620,44,2603,2621,2604,110,498,1277,1223,418]⟩))
          (.leaf (⟨[(25,false),(11,true),(23,false),(12,true),(71,true),(5,false),(4,false),(3,false)],[426,492,971,887,438,502,490,364,1541]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,true),(11,true),(71,true),(2,false),(23,false),(12,true),(5,false),(3,false)],[2577,967,2553,430,151,1115,226]⟩))
          (.leaf (⟨[(12,true),(71,true),(2,false),(5,false),(4,false),(3,false)],[2620,2622,2623,2624]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(25,false),(22,true),(31,true),(11,false),(23,true),(12,false),(71,true),(6,true),(5,false),(3,false),(2,false)],[28,30,859,1387,86,758,32,359]⟩))
          (.leaf (⟨[(15,false),(22,true),(31,true),(11,false),(12,false),(5,false),(3,false),(2,false)],[8,86,20,1369]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(22,true),(31,true),(11,false),(23,true),(12,false),(71,true),(6,true),(5,false),(3,false),(2,false)],[2627,30,2626,355,110]⟩))
          (.leaf (⟨[(11,false),(23,true),(71,true),(5,false),(4,false),(3,false),(2,false)],[2625,2614,0,8,6,2627,2628,1383,1415,174,32,353]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(11,true),(23,true),(12,false),(71,true),(6,true),(5,false),(3,false),(2,false)],[28,1111,222,1109,608,353,139,20]⟩))
          (.leaf (⟨[(53,true),(7,false),(25,true),(11,true),(23,true),(12,false),(71,true),(4,false),(3,false)],[1111,1115,174,182,212,1383]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,true),(11,true),(3,false),(4,false),(71,true),(12,false),(23,true),(5,false)],[2596,2631,222,1109,1121,208]⟩))
          (.leaf (⟨[(23,true),(71,true),(5,false),(4,false),(3,false),(2,false)],[2625,2614,2629,2630,2632]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(16,true),(43,true),(34,true),(25,false),(14,true),(23,false),(12,false),(71,true),(4,false),(3,false)],[2608,1335,1295,424,190,1289]⟩))
          (.fork 1
            (.leaf (⟨[(25,false),(71,true),(5,false),(4,false),(3,false),(2,false)],[2625,2633,12,14,426,492,28,2634,498,222,430,1051,1233,4]⟩))
            (.leaf (⟨[(71,true),(5,false),(2,false),(3,false),(4,false)],[2625,2633,14,12,2635,1115,498,222,1055,1053,4,174,1051]⟩))))))

private def steps062 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(23,true),(5,false),(4,false),(3,false),(2,false)],[2636,550,2599,2547]⟩))
          (.leaf (⟨[(11,false),(23,true),(12,true),(5,false),(4,false),(3,false),(2,false)],[2636,2438,2108,2614,2547,2,72,74,718,834,251,1193,1379,370]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(11,true),(25,true),(23,true),(12,true),(71,false),(5,false),(4,false),(3,false)],[2438,935,782,190,1113]⟩))
          (.leaf (⟨[(23,true),(12,true),(5,false),(4,false),(3,false),(2,false)],[2636,2438,2637,2638,2639,778,282,965,923,782]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(5,false),(4,false),(3,false),(2,false)],[2636,2438,2108,2614,2640,44,42,2612,606,498,830,849]⟩))
          (.leaf (⟨[(5,false),(4,false),(2,false),(3,false)],[2636,2108,2438,2641,4,156,2520,550,184,186,718,834,1377,1218,664,1365,1367,2138]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(17,true),(53,true),(25,false),(11,false),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2642,1005,390,1283,1281,1223,10,96,394,787]⟩))
          (.leaf (⟨[(17,true),(53,true),(25,false),(11,false),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2642,2643,66,68,347]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(44,true),(35,true),(53,true),(25,false),(11,false),(12,true),(71,true),(3,false),(2,false)],[1227,1171,386,10,1175]⟩))
          (.leaf (⟨[(53,true),(25,false),(2,false),(11,false),(23,true),(12,true),(71,true),(4,false),(3,false)],[2644,34,74,2645,2,66,1219]⟩)))
        (.fork 1
          (.leaf (⟨[(17,true),(25,false),(11,false),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2646,2642,2582,231,1277,608]⟩))
          (.leaf (⟨[(25,false),(11,false),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2642,2646,2647,34,74,1112,1491,1287,390,82,10,785]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,true),(53,true),(25,true),(11,false),(23,true),(71,true),(4,false),(3,false),(2,false)],[1121,1129,10,62,26,1453,1447,1487,402]⟩))
          (.leaf (⟨[(53,true),(25,true),(11,false),(23,true),(71,true),(4,false),(3,false),(2,false)],[2642,617,2649,34,74,82,1447,1495,1491,654]⟩)))
        (.fork 1
          (.leaf (⟨[(11,false),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2642,2648,617,2650,108,1121,931,34,776,1287]⟩))
          (.fork 1
            (.leaf (⟨[(6,false),(43,false),(22,true),(44,false),(13,true),(35,false),(25,false),(12,true),(4,false)],[706,514,883]⟩))
            (.leaf (⟨[(53,true),(25,false),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2651,2642,935,1111,66,1003,394,871,1487,1005,422,720,312,627,2652,855,483,1506]⟩))))))

private def steps063 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(13,true),(35,false),(53,false),(23,true),(12,true),(4,false),(3,false),(2,false)],[394,666,871]⟩))
          (.leaf (⟨[(35,false),(17,false),(25,false),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2653,2642,190,2654,1223,390,460,507]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(35,true),(53,false),(25,false),(11,true),(23,true),(12,true),(71,true),(3,false),(2,false)],[1227,386,867,901,434]⟩))
          (.leaf (⟨[(6,true),(44,false),(8,true),(52,true),(14,false),(13,false),(71,true),(5,true)],[855,857,1326]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(25,false),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2653,2651,2642,2655,2656,66,78,107,971,1123,272,390,280,1051,2657,820,442,911]⟩))
          (.leaf (⟨[(25,false),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2651,2642,2653,2658,1109,119,608]⟩)))
        (.fork 1
          (.leaf (⟨[(17,false),(16,false),(35,false),(25,true),(11,true),(23,true),(71,true),(4,false),(3,false),(2,false)],[2642,617,190,258,312,1055,495,394]⟩))
          (.leaf (⟨[(13,true),(17,true),(35,false),(25,true),(11,true),(71,true),(3,false),(2,false)],[1055,1061,394]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(6,false),(44,false),(22,true),(32,true),(35,false),(23,true),(4,false),(3,false)],[706,696,1373]⟩))
          (.leaf (⟨[(6,true),(22,true),(7,true),(13,false),(52,false),(16,false),(53,true),(23,true),(71,true),(5,true)],[483,859,1312]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2651,2659,967,2642,1111,1115,2660,1109,2661,178,272,971,402,396,1487,2663,290,452,873]⟩))
          (.leaf (⟨[(13,true),(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2664,2651,2659,967,1055,2654]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2642,2651,2659,967,617,2664,2665,190,280,1121]⟩))
          (.leaf (⟨[(6,false),(31,true),(34,false),(22,true),(35,false),(17,false),(11,true),(25,false),(3,false),(2,false)],[246,442,873]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(22,true),(35,false),(17,false),(11,true),(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2666,2642,418,384,2667,855,450,698,879]⟩))
          (.fork 1
            (.leaf (⟨[(16,false),(6,true),(14,false),(26,false),(34,true),(35,false),(17,false),(25,false),(23,false),(12,true),(71,true),(5,true),(3,false),(2,false)],[144,258,785,1130,855,237,1266]⟩))
            (.leaf (⟨[(44,false),(35,false),(13,true),(17,false),(11,true),(53,true),(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2666,2642,394,2668,971,1283,887,396,2652,2669,885]⟩))))))

private def steps064 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(13,true),(17,false),(11,true),(53,true),(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2666,2670,1171,1223,366,2668]⟩))
          (.leaf (⟨[(6,false),(32,false),(16,false),(43,false),(23,false),(12,true),(4,false),(3,false),(2,false)],[290,2574]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(17,false),(11,true),(53,true),(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2666,2642,2671,1227,486,1285,1287,144,100,789,787,2672,855,767,1310]⟩))
          (.leaf (⟨[(17,false),(11,true),(2,false),(53,true),(25,false),(12,true),(71,true),(4,false),(3,false)],[2673,66,190,1279,1285,422]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(13,true),(35,false),(17,true),(11,true),(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2666,2642,394,1049,486,2652,548,855,139,450]⟩))
          (.leaf (⟨[(13,true),(35,false),(11,true),(53,true),(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2674,2666,2642,2675,1171,362,422,428,1217,1219,2672,855,139,450]⟩)))
        (.fork 1
          (.leaf (⟨[(16,true),(17,true),(53,true),(25,false),(23,false),(12,true),(71,true),(5,true),(3,false)],[1279,347,424]⟩))
          (.leaf (⟨[(11,true),(53,true),(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2666,2642,2674,2677,66,2676,1227,486,386,1281,897,390]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(53,true),(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2678,34,74,2645,2,66,1219]⟩))
          (.leaf (⟨[(6,false),(8,false),(44,false),(14,false),(31,false),(34,true),(11,false),(53,true),(71,true),(2,false)],[84,708,1571]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2666,2642,2678,2679,2677,62,66,26,1217,1335,1333,1227,1223,398,100,394,567,2680,335,859,1074]⟩))
          (.leaf (⟨[(22,false),(53,false),(25,false),(23,false),(71,true),(5,true),(4,false),(3,false)],[390,366,500,785]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,true),(35,true),(44,true),(25,false),(12,true),(71,true),(3,false),(2,false)],[1219,1225,386]⟩))
          (.leaf (⟨[(25,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2666,2642,2681,498,430,2682,899,2683,62,26,1128,1221]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(53,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2684,2666,2642,967,1115,42,1055,2661,394,112,895,418,927,362,891,893,2672,855,633,450]⟩))
          (.fork 1
            (.leaf (⟨[(13,true),(44,true),(53,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2685,2684,2666,2621,1171]⟩))
            (.leaf (⟨[(44,true),(53,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2685,2666,2686,2,42,1169]⟩))))))

private def steps065 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(22,true),(53,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2685,2687,74,2684,1061,2,1217,893,62]⟩))
          (.leaf (⟨[(53,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2666,2642,2685,2687,2688,366,394,1279,787,70]⟩)))
        (.fork 1
          (.leaf (⟨[(6,false),(52,true),(14,false),(34,false),(43,false),(11,false),(12,true),(4,false),(2,false)],[62,84,682,1241]⟩))
          (.leaf (⟨[(13,true),(17,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2684,2666,2689,430,967,498,2642,2621,1227,1223,1177,486,108,2690,855,857,1084]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(12,true),(71,true),(4,false),(3,false),(2,false)],[2684,2666,2689,430,967,2691,2,1004,1415]⟩))
          (.leaf (⟨[(13,true),(12,true),(71,true),(4,false),(3,false),(2,false)],[2692,2684,2666,2689,430,967,2621,1227,1277,486]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(71,true),(2,false),(4,false),(3,false)],[2666,2684,2689,430,967,2692,2693,2,42,1217,1287,486]⟩))
          (.leaf (⟨[(13,true),(8,false),(14,true),(23,false),(53,true),(25,false),(71,true),(4,false),(2,false)],[1335,486,548,1339]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(25,false),(11,true),(71,true),(4,false),(3,false),(2,false)],[2694,28,2642,1111,12,341,2695,4,184,1001]⟩))
          (.leaf (⟨[(6,false),(22,false),(13,true),(17,false),(7,false),(16,true),(25,false),(12,false),(71,true),(3,false)],[518,242,1345]⟩)))
        (.fork 1
          (.leaf (⟨[(35,false),(23,true),(53,false),(16,true),(25,false),(11,true),(12,false),(71,true),(5,true),(4,false),(3,false)],[107,470,780,1123,1109,220,186,190,507,390,921,2697,855,95,1254]⟩))
          (.leaf (⟨[(13,true),(35,true),(25,false),(71,true),(4,false),(3,false),(2,false)],[2694,28,1231,384,386,1235,1233,186]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(25,false),(11,true),(71,true),(4,false),(3,false),(2,false)],[2696,2694,28,2642,107,2698,2699,4,172,180,1049,1417,36]⟩))
          (.leaf (⟨[(25,false),(11,true),(71,true),(4,false),(3,false),(2,false)],[2694,2642,28,2696,2700,498,2682,1051]⟩)))
        (.fork 1
          (.leaf (⟨[(6,false),(34,false),(13,true),(22,false),(26,false),(43,true),(16,false),(71,true),(4,false),(3,false)],[534,234,1347]⟩))
          (.fork 1
            (.leaf (⟨[(53,true),(11,true),(71,true),(4,false),(3,false),(2,false)],[2701,2694,2642,1115,12,1111,617,2631,174,623,1495,1487,36,184,394,1109,965,2702,95,859,1242]⟩))
            (.leaf (⟨[(23,true),(11,true),(71,true),(4,false),(3,false),(2,false)],[2703,2701,2694,2642,617,220,1121,105,36,262,186,194,1421]⟩))))))

private def steps066 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(71,true),(4,false),(3,false),(2,false)],[2694,2642,2701,2703,2704,12,498,430,105,1055,4,180,1419]⟩))
          (.leaf (⟨[(6,false),(44,true),(35,true),(22,true),(11,false),(12,false),(3,false),(2,false)],[16,22,1407]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(25,false),(71,true),(4,false),(3,false),(2,false)],[2705,2694,30,28,6,2642,347,34,74,787,926,10,349,2706,855,323,128]⟩))
          (.leaf (⟨[(23,true),(25,false),(71,true),(4,false),(3,false),(2,false)],[2707,2705,2694,30,28,6,2642,619,38,938,507,787,2662,483,353,50]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(71,true),(4,false),(3,false),(2,false)],[2694,2705,6,2642,28,2707,2708,12,498,430,341,2706,608,855,323,128]⟩))
          (.leaf (⟨[(6,false),(43,true),(25,true),(31,true),(11,false),(12,false),(3,false),(2,false)],[16,22,1397]⟩)))
        (.fork 1
          (.leaf (⟨[(71,true),(4,false),(3,false),(2,false)],[2642,2694,2705,0,6,2709,1415,34,32,617,12,341,62,26,1413,2710,331,801,958]⟩))
          (.leaf (⟨[(25,false),(11,true),(12,true),(4,false),(3,false),(2,false)],[2711,2438,462,550,66,1225,554,386,903]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(53,true),(11,true),(12,true),(4,false),(3,false),(2,false)],[2712,2711,2438,722,190,891,1053,1113,1546,396,939]⟩))
          (.leaf (⟨[(53,true),(11,true),(12,true),(4,false),(3,false),(2,false)],[2711,2438,2108,2713,955,54,1255,1261,410]⟩)))
        (.fork 1
          (.leaf (⟨[(35,false),(11,true),(12,true),(4,false),(3,false),(2,false)],[2714,2712,2711,2438,2108,2642,722,190,430,891,1053,119,1085,668,718,1589,1532]⟩))
          (.leaf (⟨[(44,false),(11,true),(12,true),(4,false),(3,false),(2,false)],[2714,2712,2711,2438,718,498,931,923,1338]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(4,false),(3,false),(2,false)],[2711,2438,2108,2715,955,54,2716,1195,1201,374]⟩))
          (.leaf (⟨[(12,true),(4,false),(3,false),(2,false)],[2711,2438,2108,2642,2717,2547,2,550,718,74,72,1193,973,231,50,48,434,335]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(4,false),(3,false),(2,false)],[2718,2711,2438,4,2520,186,184,2108,2642,119,1025,12,162,329]⟩))
          (.fork 1
            (.leaf (⟨[(43,true),(4,false),(3,false),(2,false)],[2718,2719,0,2711,2438,4,2520,186,550,2108,2642,2710,331,12,10,1383]⟩))
            (.leaf (⟨[(4,false),(3,false),(2,false)],[2711,2108,2438,2718,4,2520,550,718,2719,2720,1058,1226,174,1463,1309,18]⟩))))))

private def steps067 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(53,true),(22,true),(44,false),(25,false),(71,true),(4,true),(2,false)],[1487,501,548]⟩))
          (.leaf (⟨[(5,true),(13,true),(53,true),(44,false),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2721,394,2722,47,503,283,112,470,1124,398,309,181,2667,59,861,1308]⟩)))
        (.fork 1
          (.leaf (⟨[(5,false),(23,false),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false)],[426,438,971]⟩))
          (.leaf (⟨[(53,true),(44,false),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[394,2721,2722,2724,47,831,2723,996]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(23,true),(53,false),(22,true),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2721,871,45,420,434,971]⟩))
          (.leaf (⟨[(34,false),(17,false),(31,true),(5,true),(13,false),(44,false),(35,false),(25,false),(71,true),(11,true),(3,false),(2,false)],[394,2721,47,460,1292,2667,2657]⟩)))
        (.fork 1
          (.leaf (⟨[(34,true),(32,true),(14,false),(23,true),(53,false),(25,false),(71,true),(11,true),(12,true)],[971,921,1126]⟩))
          (.leaf (⟨[(5,true),(44,false),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[394,2725,430,2726,2721,47,1176,1174,2728,460,2727,83]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2721,394,2725,430,2726,2729,664,869,226,286,83]⟩))
          (.leaf (⟨[(5,true),(13,false),(16,false),(23,true),(53,true),(44,true),(35,false),(25,false),(71,true),(12,true),(3,false),(2,false)],[2721,835,505,831,422,470,1064,343,994,2663,122,458,917]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(53,true),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2730,2721,1111,1003,2731,102,1283,1001,1169,420,380,939,2590,847,821,640]⟩))
          (.leaf (⟨[(53,true),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2730,2721,2732,2724,835,831,422,418,157,1283,996]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2733,430,2730,2721,45,2726,1223,382,790,1059,2590,57,849,586]⟩))
          (.leaf (⟨[(6,false),(31,false),(22,false),(32,true),(13,false),(23,true),(12,true),(3,false)],[164,376,917]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2734,2733,430,2730,2721,835,608,422,780,231,507,785,675,219,1232,2735,95,849,1308]⟩))
          (.fork 1
            (.leaf (⟨[(22,true),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2736,2734,2733,430,2730,2721,1051,1491,102,780,1011,559,1332,2590,887,59,849,1308]⟩))
            (.leaf (⟨[(6,false),(32,true),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2737,2736,2734,2733,430,2730,2590,2735,903]⟩))))))

private def steps068 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(35,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2737,2736,2733,430,2730,420,790,2738,847,472,911,1392]⟩))
          (.leaf (⟨[(35,false),(25,false),(2,false),(71,true),(11,true),(12,true),(3,false)],[2730,2733,430,2736,2737,2739,971,2590,432,470,847,747,472]⟩)))
        (.fork 1
          (.leaf (⟨[(6,false),(34,false),(14,false),(22,true),(23,true),(44,false),(35,true),(25,false),(11,true),(12,true),(3,false),(2,false)],[442,446,911,875,953,1328]⟩))
          (.leaf (⟨[(6,true),(22,true),(13,false),(53,false),(23,true),(44,false),(11,true),(4,true)],[59,477,1324]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(22,true),(5,true),(23,true),(44,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2740,935,2656,2721,47,2742,2741,971,2728,434]⟩))
          (.leaf (⟨[(5,true),(23,true),(44,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2740,935,2656,2743,1488,1109,923,1287,1068,76,382,1006,107,2657,518,446,1501]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(44,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2740,2721,935,2656,2744,496,664,2742,869,2590,2741,971]⟩))
          (.leaf (⟨[(53,true),(5,true),(35,true),(25,false),(71,true),(3,false),(2,false)],[2721,671,831,386]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(22,true),(5,true),(44,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2740,2745,2746,1494,1227,2721,47,1049,887,1008,112,418,559,2657,424,582,442,1567]⟩))
          (.leaf (⟨[(6,false),(34,false),(22,false),(44,false),(35,true),(25,false),(11,true),(12,true),(3,false),(2,false)],[522,446,955]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(44,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2745,2740,2746,1494,1227,2747,1488,1004,1287,1217,1008,388,971,2748,2657,815,635,524]⟩))
          (.leaf (⟨[(44,false),(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2740,2721,2745,2749,426,971,398,727,424,622,552,1543]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(44,true),(35,true),(25,false),(71,true),(3,false),(2,false)],[2721,835,673,422]⟩))
          (.leaf (⟨[(25,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2721,2740,2750,899,2683,2751,102,1287,422,484,937,1177,620,992,729,935,2590,707,843,1572]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(44,false),(5,true),(71,true),(11,true),(12,true),(3,false),(2,false)],[2721,2752,967,394,491,557,493,45,720,716,1548,219,619,1336,398,2663,458,696,1399]⟩))
          (.fork 1
            (.leaf (⟨[(44,false),(5,true),(71,true),(11,true),(12,true),(3,false),(2,false)],[2752,967,2721,394,557,491,2753,430,428,831,939,1492]⟩))
            (.leaf (⟨[(34,false),(22,true),(16,false),(53,true),(23,true),(13,false),(44,true),(5,true),(35,false),(71,true),(3,false),(2,false)],[2721,505,835,464,2663,458,738,1477]⟩))))))

private def steps069 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(34,true),(22,true),(53,true),(43,false),(13,false),(44,true),(25,true),(12,true)],[951,2483]⟩))
          (.leaf (⟨[(22,true),(53,true),(23,true),(5,true),(71,true),(11,true),(12,true),(3,false),(2,false)],[1111,2752,1115,2721,493,617,2754,1055,967,2755,2756,448,1559,911,1316]⟩)))
        (.fork 1
          (.leaf (⟨[(6,false),(22,false),(26,false),(8,false),(44,true),(35,false),(25,true),(71,true),(3,false)],[458,542,1503]⟩))
          (.leaf (⟨[(53,true),(23,true),(5,true),(71,true),(11,true),(12,true),(3,false),(2,false)],[2721,2754,505,2752,493,617,835,967,1115,2757,2758,95,827,1318]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(6,false),(53,false),(26,false),(23,true),(35,false),(11,true),(12,true),(3,false),(2,false)],[756,452,911]⟩))
          (.leaf (⟨[(23,true),(5,true),(71,true),(11,true),(12,true),(3,false),(2,false)],[2721,2754,835,2752,967,493,505,2759,612,1484,105,2760,59,847,1318]⟩)))
        (.fork 1
          (.leaf (⟨[(22,true),(43,false),(14,false),(34,true),(53,true),(23,false),(13,false),(44,true),(35,false),(25,true),(71,true),(12,true),(4,true),(2,false)],[557,2756,448,984,1559]⟩))
          (.leaf (⟨[(6,false),(16,true),(26,false),(34,true),(35,false),(11,true),(3,false),(2,false)],[458,452,945]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(71,true),(11,true),(12,true),(3,false),(2,false)],[2752,967,2721,2754,1055,835,2761,430,418,1115,831,971,2762,992,1279,428,2763,827,353,986]⟩))
          (.leaf (⟨[(53,true),(22,true),(44,false),(23,true),(5,false),(35,false),(25,true),(71,true),(11,true),(4,true),(3,false)],[557,1115,1487,226,286,720,311]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(71,true),(11,true),(12,true),(3,false),(2,false)],[2752,2764,2624,967,2721,394,2765,664,891,893,869,1342]⟩))
          (.leaf (⟨[(53,true),(71,true),(11,true),(12,true),(3,false),(2,false)],[2752,2766,1055,2764,2624,967,1115,1111,1495,40,214,2756,90,450,1135]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(22,true),(71,true),(11,true),(12,true),(3,false),(2,false)],[2767,2766,2752,2764,2624,967,2721,557,1051,1491,344,788,780,1049,1011,973,2760,59,847,1318]⟩))
          (.leaf (⟨[(71,true),(11,true),(12,true),(3,false),(2,false)],[2721,2752,967,2764,2624,2766,1055,2767,2768,40,1121,931,76,382,561,2760,515,843,586]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(5,true),(24,false),(35,true),(25,false),(71,false),(12,true),(4,true),(3,false)],[2438,2108,1502,819,1514,1263,1338,1334,1575,811,446]⟩))
          (.fork 1
            (.leaf (⟨[(5,true),(24,false),(25,false),(71,false),(12,true),(3,false),(2,false)],[462,2108,2721,2770,673,823,410]⟩))
            (.leaf (⟨[(25,false),(11,true),(12,true),(3,false),(2,false)],[2769,2438,2108,462,955,2771,610,935,426,2612,996,984,1563]⟩))))))

private def steps070 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(35,false),(5,true),(25,true),(71,false),(11,true),(3,false),(2,false)],[2438,2721,394,47,491,1338]⟩))
          (.leaf (⟨[(53,true),(44,true),(5,true),(11,true),(12,true),(3,false),(2,false)],[2721,2769,2108,823,2520,2438,819,370,1259,959,982,466,1062,945]⟩)))
        (.fork 1
          (.leaf (⟨[(35,false),(5,true),(11,true),(12,true),(3,false),(2,false)],[2772,2769,2438,2721,2773,2520,2774,430,493,1334,382,931]⟩))
          (.leaf (⟨[(53,true),(24,false),(35,true),(5,true),(62,true),(3,false),(2,false)],[2721,671,819,374]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(5,true),(11,true),(12,true),(3,false),(2,false)],[2769,2108,2775,955,2776,2772,2438,2721,493,1334,931,943,466]⟩))
          (.leaf (⟨[(44,false),(14,false),(7,true),(23,false),(53,false),(24,false),(5,true),(71,false),(4,true)],[2438,1482,1338,1744,809]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(11,true),(12,true),(3,false),(2,false)],[2772,2769,2108,2721,2775,955,2776,2777,606,105,2778,563,731,466]⟩))
          (.leaf (⟨[(35,false),(11,true),(12,true),(3,false),(2,false)],[2779,2772,2769,2108,2721,782,927,786,432,637,563,959,696,408,513]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(11,true),(12,true),(3,false),(2,false)],[2769,2108,2780,955,2779,2438,935,2612,414,40,984,875]⟩))
          (.leaf (⟨[(44,false),(53,false),(35,true),(5,false),(25,true),(71,false),(11,true),(12,true),(4,true),(3,false)],[778,2108,955,2438,664,891,703,1334,838,826,931,681,414]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(3,false),(2,false)],[2721,2769,2438,2772,2779,2780,2781,778,2782,1419,965,40,1004,931]⟩))
          (.leaf (⟨[(53,true),(25,false),(71,true),(35,false),(5,true),(12,true),(3,false),(2,false)],[2783,34,2721,831,283,386,60,159,183,195,996,72,2731]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(53,false),(17,true),(5,true),(12,true),(3,false),(2,false)],[2783,108,10,231]⟩))
          (.leaf (⟨[(24,true),(22,true),(44,false),(32,false),(52,true),(43,true),(31,false),(14,true),(23,true),(17,true)],[1467,1097,1534]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(32,false),(52,true),(43,true),(7,false),(31,false),(14,true),(23,true),(35,false),(11,false),(3,false),(2,false)],[2,34,2721,394,999,2786,126,450,299]⟩))
          (.fork 1
            (.leaf (⟨[(25,false),(71,true),(35,false),(5,true),(12,true),(3,false),(2,false)],[2783,34,2721,2784,430,2785,159,343,2,386,780,157,2787,285]⟩))
            (.leaf (⟨[(53,true),(71,true),(35,false),(5,true),(12,true),(3,false),(2,false)],[2788,2783,34,2721,831,283,60,2,343,347,623,10,26,1056,1547,990,988,2756,2663,458]⟩))))))

private def steps071 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(71,true),(35,false),(5,true),(12,true),(3,false),(2,false)],[2783,34,2788,2789,430,2785,1121]⟩))
          (.leaf (⟨[(35,false),(5,true),(12,true),(3,false),(2,false)],[2783,2721,34,2790,2438,2547,2,72,195]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(25,false),(71,true),(5,true),(12,true),(3,false),(2,false)],[2791,2751,2746,2783,2721,108,10,2785,1000,193,785,1112,2,2657,84,446,1369]⟩))
          (.leaf (⟨[(25,false),(71,true),(5,true),(12,true),(3,false),(2,false)],[2791,2746,2792,229,1287,608]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(44,true),(22,true),(23,true),(52,false),(43,false),(31,false),(53,true),(35,true)],[1477,1439,1522]⟩))
          (.leaf (⟨[(53,true),(71,true),(5,true),(12,true),(3,false),(2,false)],[2791,2783,2721,671,831,2,283,157,193,10,1287,1283,418,382,716,2794,138,374,271]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(71,true),(5,true),(12,true),(3,false),(2,false)],[2795,2793,2791,2783,2721,108,10,617,193,673,1002]⟩))
          (.leaf (⟨[(24,true),(34,true),(8,false),(25,true),(35,true),(11,false),(12,true),(2,false)],[1461,951,128]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(71,true),(5,true),(12,true),(3,false),(2,false)],[2791,2783,2721,2793,2795,2796,229,1287,159,776,2,895,1227,400,975,973,2797,138,1012,271]⟩))
          (.leaf (⟨[(5,true),(12,true),(3,false),(2,false)],[2783,2721,2791,2798,2438,2547,2,72,159,195,10,1338,142,795]⟩)))
        (.fork 1
          (.leaf (⟨[(32,true),(53,true),(71,true),(17,true),(5,false),(11,false),(12,true),(2,false)],[1279,1277,98]⟩))
          (.leaf (⟨[(53,true),(71,true),(35,false),(12,true),(3,false),(2,false)],[2783,34,2799,2800,10,2580,432,1283,1127,26]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(53,false),(71,true),(17,true),(12,true),(3,false),(2,false)],[2783,2721,108,10,195,1277,2,96,311]⟩))
          (.leaf (⟨[(13,true),(14,true),(23,true),(53,false),(71,true),(17,true),(35,false),(5,false),(4,true),(3,false)],[1121,311,622,790,1009,1229,664]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(52,true),(34,true),(14,true),(23,true),(53,false),(17,true),(5,false),(3,false)],[1097,1427,754]⟩))
          (.fork 1
            (.leaf (⟨[(71,true),(35,false),(12,true),(3,false),(2,false)],[2783,34,2799,2721,2801,430,2802,1121,2803,2,869,1217,394,382,484,2804,586,1018,1195]⟩))
            (.leaf (⟨[(35,false),(12,true),(3,false),(2,false)],[2783,2721,34,2805,2438,2547,2,72,195]⟩))))))

private def steps072 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(53,true),(71,true),(12,true),(3,false),(2,false)],[2799,2783,10,1279,2800,26,102,114,1453]⟩))
          (.leaf (⟨[(13,true),(14,true),(53,true),(71,true),(35,true),(5,false),(12,true),(3,false)],[1287,1227,1175,652]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(71,true),(12,true),(3,false),(2,false)],[2806,2799,2783,2721,2807,1287,1283,98,418,1279,2580,2808,2,727,1169,2564,60,515,703,1030]⟩))
          (.leaf (⟨[(71,true),(12,true),(3,false),(2,false)],[2806,2799,2783,2809,110,2802,1287,98,1291,434,422,975]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(3,false),(2,false)],[2721,2783,2799,2806,2810,2108,2438,2547,2,1054,72,703,701,195,48,142,110,513,1531,408]⟩))
          (.leaf (⟨[(14,false),(53,true),(11,true),(5,true),(35,false),(71,true),(3,false),(2,false)],[2721,831,2811,12,45,1111,4,172,28,1224,491,503,2663,458,196,1477]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(26,true),(17,false),(8,false),(44,true),(31,true),(53,true),(5,true),(12,false),(4,true),(3,false)],[2088,599,250]⟩))
          (.leaf (⟨[(53,true),(11,true),(5,true),(35,false),(71,true),(3,false),(2,false)],[2811,2721,831,2812,1115,47,28,386,4,394,341,275,283,36,2813,20,450,2185]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(5,true),(35,false),(71,true),(3,false),(2,false)],[2811,2721,2814,430,45,4,47,220,1174,617,119,725,507,2727]⟩))
          (.leaf (⟨[(53,true),(8,true),(17,true),(5,true),(71,true),(3,false),(2,false)],[2811,2721,831,283,172,4,343,501,12]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(31,true),(32,true),(13,false),(23,true),(8,true),(5,true),(35,false),(12,false)],[1375,593,1202]⟩))
          (.leaf (⟨[(5,true),(35,false),(71,true),(3,false),(2,false)],[2811,2721,2815,34,32,2816,430,617,28,30,341,309,10,1174,2817,20,22,355]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(53,true),(11,true),(35,false),(71,true),(3,false),(2,false)],[2818,2811,12,226,1111,1109,210]⟩))
          (.leaf (⟨[(13,true),(52,false),(26,true),(16,true),(11,true),(5,false),(71,true),(2,false)],[1059,1063,484]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(44,false),(13,false),(32,true),(26,true),(14,true),(53,true),(11,true),(12,false)],[1441,1091,1198]⟩))
          (.fork 1
            (.leaf (⟨[(53,true),(11,true),(35,false),(71,true),(3,false),(2,false)],[2818,2811,2819,1115,28,1111,438,1119,422,2820,4,1001,184,2821,20,574,353]⟩))
            (.leaf (⟨[(11,true),(35,false),(71,true),(3,false),(2,false)],[2818,2811,2721,2822,430,222,1109,210,780,311,71,4]⟩))))))

private def steps073 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(35,false),(71,true),(3,false),(2,false)],[2818,2811,2823,8,14,32,34,2721,669,501,2,898,311,281,309,104,24,96,1453,2224,590,958,1571]⟩))
          (.leaf (⟨[(13,true),(14,false),(35,false),(71,true),(3,false),(2,false)],[2824,2818,2811,2823,8,14,32,34,2721,311,309,104,24,780,557,725,1445,1777,2260]⟩)))
        (.fork 1
          (.leaf (⟨[(13,false),(35,false),(71,true),(3,false),(2,false)],[2818,2811,2823,14,32,34,2721,2,4,2627,557,301,2628,48]⟩))
          (.leaf (⟨[(35,false),(71,true),(3,false),(2,false)],[2811,2721,2818,2823,34,14,2824,2826,2803,2825]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(11,true),(5,true),(71,true),(3,false),(2,false)],[2827,2811,2721,671,831,2746,1115,12,1156,45,491,4]⟩))
          (.leaf (⟨[(14,false),(11,true),(5,true),(71,true),(3,false),(2,false)],[2828,2827,2811,2721,220,12,119,45,617,36,4,28,2751,619,969,2742,172,236,446,1021]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(11,true),(5,true),(71,true),(3,false),(2,false)],[2721,2811,2829,47,4,45,2828,2827,28,2751,277,1494]⟩))
          (.leaf (⟨[(24,true),(34,true),(25,true),(23,false),(14,true),(53,false),(11,true),(5,true),(35,true),(2,false)],[1461,93,582]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,true),(11,true),(5,true),(71,true),(3,false),(2,false)],[2830,2721,2811,2829,47,4,45,2828,2827,937,901,1059,1380,2831,20,1368,267]⟩))
          (.leaf (⟨[(24,true),(16,false),(34,false),(52,true),(25,true),(14,true),(5,true),(3,false)],[1079,575,234]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(5,true),(71,true),(3,false),(2,false)],[2827,2811,2721,2828,2829,47,4,2830,105,1055,2832,36,434,612,398,965,1291,2833,20,1476,1149]⟩))
          (.leaf (⟨[(24,false),(32,false),(22,false),(13,true),(31,false),(5,true),(3,false),(2,false)],[2811,2721,20,1368,267]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(5,true),(71,true),(3,false),(2,false)],[2834,2827,2811,2721,671,2746,2,283,36,623,503,24,1451,1453,12,281,2835,1461,1103,128]⟩))
          (.leaf (⟨[(14,false),(5,true),(71,true),(3,false),(2,false)],[2836,2834,2827,2811,108,12,10,617,787,30]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(5,true),(71,true),(3,false),(2,false)],[2837,2834,2827,2811,2721,28,30,2751,277,343,1052]⟩))
          (.fork 1
            (.leaf (⟨[(62,true),(34,true),(23,true),(25,true),(11,false),(35,true),(71,true),(12,false)],[1447,1509,1461,914]⟩))
            (.leaf (⟨[(23,true),(5,true),(71,true),(3,false),(2,false)],[2838,2837,2834,2827,2811,2721,617,1447,1121,493,38,619,24,60,2839,128,1252,267]⟩))))))

private def steps074 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(34,true),(22,true),(32,false),(17,false),(13,true),(25,true),(14,true),(35,true),(12,false)],[1461,983,1252]⟩))
          (.leaf (⟨[(24,false),(32,false),(13,true),(5,true),(3,false),(2,false)],[2811,2721,20,410,267]⟩)))
        (.fork 1
          (.leaf (⟨[(33,false),(17,false),(13,true),(53,false),(11,false),(5,true),(3,false),(2,false)],[2811,2721,1256,18,267]⟩))
          (.leaf (⟨[(17,false),(13,true),(5,true),(71,true),(3,false),(2,false)],[2838,2836,2834,2827,2811,2721,2843,1459,20,1088,267]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(5,true),(71,true),(3,false),(2,false)],[2840,2838,2837,2836,2834,2827,2811,2721,2844,343,285,1061,24,1233,1289,552,2842,1041,1461,1474]⟩))
          (.leaf (⟨[(5,true),(71,true),(3,false),(2,false)],[2827,2811,2834,2838,2845,2,4,1415]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(25,false),(11,true),(71,true),(3,false),(2,false)],[2811,28,2846,2827,12,1111,2630,222,196,204,933,1437,434]⟩))
          (.leaf (⟨[(25,false),(11,true),(71,true),(3,false),(2,false)],[2846,2827,2811,28,2847,1291,422,420,1119,1293,36]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(23,true),(14,false),(25,true),(11,true),(5,false),(35,true),(71,true),(3,false)],[1111,1451,214]⟩))
          (.leaf (⟨[(14,false),(11,true),(71,true),(3,false),(2,false)],[2848,2846,2827,2811,12,2849,222,220,965,151,216]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(52,true),(17,true),(53,false),(14,true),(25,true),(5,false),(71,true),(2,false)],[1061,1339,496]⟩))
          (.leaf (⟨[(24,true),(43,false),(13,false),(32,true),(34,false),(17,true),(14,true),(25,true),(11,true),(71,true)],[913,1137,1186]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(71,true),(3,false),(2,false)],[2846,2827,2811,2721,2848,2850,1115,222,965,1121,418,1119,434,2851,4,1049,83,2852,20,592,1135]⟩))
          (.leaf (⟨[(24,true),(71,true),(3,false),(2,false)],[2846,2811,2853,8,2827,14,1447,28,1291,2721,30,727,2,309,108,38,1441,1139,18]⟩)))
        (.fork 1
          (.leaf (⟨[(71,true),(3,false),(2,false)],[2811,2721,2827,2846,2853,14,8,1447,28,30,727,2854,20,374,289]⟩))
          (.fork 1
            (.leaf (⟨[(5,true),(11,true),(3,false),(2,false)],[2811,2855,2438,4,2520,184,2721,83,254,36,567,1226,2108,533,2776,47,1334]⟩))
            (.leaf (⟨[(11,true),(3,false),(2,false)],[2855,2108,2811,2438,4,2721,2520,184,533,1222,83,36,254,567,71,807,1226,28,2856,222,414,1451]⟩))))))

private def steps075 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(26,false),(11,false),(15,true),(8,true),(22,true),(71,false),(4,true)],[2520,2438,1054,2108,491,329,1118]⟩))
          (.leaf (⟨[(3,false),(2,false)],[2721,2811,2855,2108,2438,4,2520,1222,184,533,20,2857,2,22,701,535,36,1058,313,2858,98,414,1379]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(7,true),(52,true),(8,true),(34,false),(25,false),(35,false),(12,true),(5,true),(11,true),(71,true),(3,true)],[773,15,185,173,1388,7,2652,161,855,1562]⟩))
          (.leaf (⟨[(53,true),(14,false),(25,false),(35,false),(12,true),(5,true),(11,true),(71,true),(2,false)],[2859,15,223,779,112,1292,773,253,416,2860,66,996,831]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(25,false),(35,false),(12,true),(5,true),(11,true),(71,true),(2,false)],[2859,15,2861,1450,971,1126,253,211,608]⟩))
          (.leaf (⟨[(53,true),(14,true),(25,false),(35,false),(12,true),(5,true),(71,true),(2,false)],[2859,221,779,460]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(32,false),(52,true),(8,true),(26,false),(34,true),(14,true),(23,false),(12,true),(3,true)],[185,1163,1390]⟩))
          (.leaf (⟨[(25,false),(35,false),(12,true),(5,true),(11,true),(71,true),(2,false)],[2859,15,2862,2863,1450,971,217,215,624,612,146,773,2864,66,1066,187]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(53,false),(32,true),(25,true),(12,true),(5,true),(11,true),(71,true),(2,false)],[2859,15,157,1055,498]⟩))
          (.leaf (⟨[(24,true),(34,false),(32,true),(17,true),(52,false),(16,true),(25,true),(35,false),(12,true),(11,true)],[915,1143,1574]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(35,false),(12,true),(5,true),(11,true),(71,true),(2,false)],[2859,2865,31,15,100,253,211,112,428,626,223,971,2866,42,1162,187,7,2867,982,524,641]⟩))
          (.leaf (⟨[(13,true),(35,false),(12,true),(5,true),(11,true),(71,true),(2,false)],[2865,2868,1115,2859,31,15,1055,2866,1388,416,895]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(43,true),(22,true),(52,false),(32,true),(34,false),(35,false),(12,true),(11,true),(71,true)],[915,1499,1574]⟩))
          (.leaf (⟨[(17,false),(34,false),(35,false),(12,true),(5,true),(11,true),(71,true),(2,false)],[2868,2859,2865,31,464,1119,39,15,416,2869,76,1232,7,2870,54,568,199]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(17,true),(8,false),(34,false),(53,false),(25,true),(35,false),(23,false),(11,true),(2,false)],[498,728,1053]⟩))
          (.fork 1
            (.leaf (⟨[(34,false),(35,false),(12,true),(5,true),(11,true),(71,true),(2,false)],[2865,2868,1115,2859,31,15,464,39,2871,2872,187,159,732]⟩))
            (.leaf (⟨[(24,true),(43,false),(34,true),(13,false),(14,true),(7,false),(25,true),(12,true),(5,true),(11,true)],[951,93,292]⟩))))))

private def steps076 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(12,true),(5,true),(11,true),(71,true),(2,false)],[2859,15,2865,31,2868,2869,2873,215,925,64,887,391,2874,54,1434,1303]⟩))
          (.leaf (⟨[(13,true),(34,false),(12,true),(5,true),(11,true),(71,true),(2,false)],[2859,2875,783,15,1227,486,7,157,1380]⟩)))
        (.fork 1
          (.leaf (⟨[(13,false),(14,false),(25,false),(35,true),(23,false),(71,true),(2,false)],[2859,42,996,723]⟩))
          (.leaf (⟨[(13,true),(12,true),(5,true),(11,true),(71,true),(2,false)],[2875,967,2859,783,15,1227,2876,486,779,193,608]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(26,true),(4,false),(53,true),(8,false),(14,true),(13,false),(35,true),(12,true),(11,true)],[1091,963,296]⟩))
          (.leaf (⟨[(12,true),(5,true),(11,true),(71,true),(2,false)],[2859,15,2875,783,967,2878,2877,229,227,608,76,144,779,1279,7,78,2879,54,1430,1261]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(16,true),(53,false),(44,true),(31,true),(26,true),(14,false),(12,false),(11,true),(71,true)],[1409,1133,1258]⟩))
          (.leaf (⟨[(13,true),(34,false),(23,true),(14,false),(25,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[460,119,1292,2880,972,627,45,991,384,730,1003,1294,2881,514,950,95]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(23,true),(14,false),(25,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[2880,2859,460,119,1292,773,2882,894,1176,507]⟩))
          (.leaf (⟨[(24,true),(8,true),(52,true),(53,false),(34,true),(23,true),(14,false),(12,false),(5,true)],[1427,593,1258]⟩)))
        (.fork 1
          (.leaf (⟨[(6,true),(52,true),(53,false),(34,true),(23,true),(35,false),(12,false),(5,true),(11,true),(3,true)],[95,739,1260]⟩))
          (.leaf (⟨[(52,true),(13,true),(34,true),(23,true),(14,false),(25,false),(35,false),(12,false),(5,true),(11,true),(71,true),(3,true)],[45,779,1109,991,2885,514,1427,2884,250]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(34,true),(23,true),(14,false),(25,false),(35,false),(12,false),(5,true),(11,true),(71,true),(3,true)],[779,45,2886,1284,921,107,1454,832,656,1059,2881,514,1078,95]⟩))
          (.leaf (⟨[(23,true),(14,false),(25,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[2880,2859,2883,779,2887,1174,365,906,994,1445,619,2885,659,653,1176,64,514,2881]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(44,true),(13,true),(53,false),(34,true),(26,true),(14,false),(12,false),(11,true),(71,true)],[1457,1031,1258]⟩))
          (.fork 1
            (.leaf (⟨[(13,true),(14,false),(25,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[2859,2880,2888,930,779,942,1059,1494,719,486,2889,514,1438,743]⟩))
            (.leaf (⟨[(14,false),(25,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[2880,2859,2888,942,930,779,2890,42,996,1174,719,661,1413,1388]⟩))))))

private def steps077 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(14,true),(25,false),(35,false),(12,false),(5,true),(11,true),(71,true)],[341,117,974]⟩))
          (.leaf (⟨[(25,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[2880,2859,2891,2892,460,779,215,608,974,1119]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(53,true),(17,true),(52,false),(23,true),(34,false),(25,true),(12,false),(71,true)],[1515,1105,1242]⟩))
          (.leaf (⟨[(13,true),(23,true),(34,false),(14,false),(25,true),(35,false),(12,false),(5,true),(11,true),(71,true)],[617,45,1055,728,730,991,1059,107,1292,1294,2894,538,962,95]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(16,true),(22,false),(17,true),(4,true),(8,false),(23,true),(25,true),(5,true),(2,false)],[481,1143,520]⟩))
          (.leaf (⟨[(23,true),(34,false),(14,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[2893,2880,2859,617,2895,192,493,1232,1164,1109,425,367,1162,464,64,1391,2896,882,524,649]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(4,true),(53,false),(16,true),(17,true),(13,true),(23,false),(25,true),(11,true),(2,false)],[57,1143,582]⟩))
          (.leaf (⟨[(13,true),(23,false),(34,false),(14,false),(25,true),(35,false),(12,false),(11,true),(71,true),(2,false)],[942,2859,1055,1059,1220,1224,1061,1388,868,189,1161,1173,728,2898,540,1466,645]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(17,true),(16,true),(53,true),(14,false),(25,true),(35,false),(12,false),(71,true)],[1515,1143,1262]⟩))
          (.leaf (⟨[(53,true),(13,false),(23,false),(34,false),(14,false),(25,true),(35,false),(12,false),(5,true),(71,true),(2,false)],[42,942,623,503,831,100,416,1232,2900,882,984,649]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(16,true),(53,false),(13,false),(23,false),(14,false),(35,false),(12,false),(11,true),(71,true),(2,false)],[1174,42,942,2881,1133,1176,582,1262,645]⟩))
          (.leaf (⟨[(34,false),(14,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[2893,2880,2897,2899,42,2901,1294,1174,2902,1438,984,647,649,1260,1262,982,1176,1027]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(53,false),(34,true),(14,false),(25,true),(12,false),(11,true),(71,true)],[1055,889,1168]⟩))
          (.leaf (⟨[(14,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[2893,2880,2859,2903,779,427,942,469,2904,42,1174,391,659,992,2902,1438,584,647]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(35,false),(5,true),(11,true),(71,true),(2,false)],[2893,2905,105,1115,2880,2859,464,117,262,260,792,1121,2872,277,155,734,2852,1438,584,647]⟩))
          (.fork 1
            (.leaf (⟨[(13,true),(52,true),(32,false),(23,false),(14,true),(25,true),(35,false),(11,true),(71,true)],[1055,995,1388]⟩))
            (.leaf (⟨[(24,true),(31,true),(13,false),(16,false),(34,true),(14,true),(25,true),(5,true),(11,true)],[105,93,1399,294]⟩))))))

private def steps078 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(5,true),(11,true),(71,true),(2,false)],[2880,2859,2893,2905,1115,105,2906,427,215,925,1284,2907,64,1170,391,182,2908,54,1434,1027]⟩))
          (.leaf (⟨[(24,true),(16,false),(53,true),(32,false),(17,true),(23,true),(52,false),(35,true)],[1439,1105,1248]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(15,true),(24,false),(8,false),(23,true),(25,false),(5,true),(11,true),(71,true),(2,false)],[2859,2909,783,608,439,45,1003,560,526,1347]⟩))
          (.leaf (⟨[(34,false),(14,false),(25,false),(5,true),(11,true),(71,true),(2,false)],[2859,2909,783,2880,930,439,972,119,933,608,1111,2910,950,1428,2911,1016,1164,1557]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(8,true),(14,false),(25,false),(52,false),(35,true),(5,true),(11,true),(3,true)],[439,119,1124]⟩))
          (.leaf (⟨[(14,false),(25,false),(5,true),(11,true),(71,true),(2,false)],[2859,2909,783,2880,2912,779,608,785,2913,2877,928,1235,1231,1168]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(32,false),(53,true),(26,true),(14,true),(25,false),(52,false),(5,true),(3,true)],[153,1007,1376]⟩))
          (.leaf (⟨[(24,true),(4,false),(13,false),(8,false),(53,true),(26,true),(14,true),(11,true)],[1091,1103,296]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(14,true),(25,false),(52,false),(35,true),(12,false),(5,true),(11,true),(2,false)],[2859,227,972,1280,117,937,439,2915,894,47,2916,54,1426,203]⟩))
          (.leaf (⟨[(13,true),(7,true),(23,true),(8,true),(34,true),(14,true),(25,false),(52,false),(5,true),(11,true),(71,true),(3,true)],[785,215,779,45,153,287,279,1376,1685,799,593,514]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(5,true),(11,true),(71,true),(2,false)],[2859,2909,783,2880,2914,227,2917,779,215,608,1128,785,117,612,2918,66,1158,723]⟩))
          (.leaf (⟨[(24,true),(16,false),(23,true),(53,true),(34,false),(14,false),(25,true),(35,true),(71,true)],[1439,1515,1244]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(13,true),(53,true),(34,false),(14,false),(5,true),(11,true),(71,true),(2,false)],[2919,1055,2859,2909,783,2880,439,617,1111,45,2920,524,538,979,95,1242]⟩))
          (.leaf (⟨[(24,true),(44,false),(13,true),(53,true),(34,false),(14,false),(25,true),(52,false),(12,false),(71,true)],[1515,1242,1137,1019,1340]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(53,true),(34,false),(14,false),(5,true),(11,true),(71,true),(2,false)],[2919,2859,2909,783,2880,1055,2921,2922,918,767,755,88,526,167]⟩))
          (.fork 1
            (.leaf (⟨[(53,true),(34,false),(14,false),(5,true),(11,true),(71,true),(2,false)],[2919,2859,2909,783,2923,1162,671,665,42,439,1111,2920,54,538,95]⟩))
            (.leaf (⟨[(24,true),(32,false),(16,false),(17,true),(25,true),(52,false),(35,true),(71,true)],[1459,1137,1248]⟩))))))

private def steps079 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(34,false),(14,false),(5,true),(11,true),(71,true),(2,false)],[2880,2859,2909,783,2924,1280,2919,1055,191,1168,832,498,901,1231,787,2925,1102,538,95]⟩))
          (.leaf (⟨[(24,true),(16,true),(53,false),(14,false),(25,true),(35,true),(12,false),(11,true),(71,true)],[1459,1133,1258]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(14,false),(5,true),(11,true),(71,true),(2,false)],[2919,2859,2909,783,2880,2924,2926,1162,1415,1006,439,42,992,2927,918,982,647]⟩))
          (.leaf (⟨[(14,false),(5,true),(11,true),(71,true),(2,false)],[2919,2859,2909,783,2880,2928,779,427,2904,965,42,1332,723]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(51,true),(15,true),(7,false),(53,false),(25,true),(52,false),(5,true),(11,true),(71,true)],[1055,267,832]⟩))
          (.leaf (⟨[(5,true),(11,true),(71,true),(2,false)],[2859,2880,2909,783,2919,2929,1115,105,227,612,1280,937,439,2831,916,568,2930,1332,1172,1423]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(53,false),(17,true),(7,true),(12,false),(8,true),(16,true),(14,false),(3,true)],[317,189,1168]⟩))
          (.leaf (⟨[(24,true),(31,true),(22,true),(26,false),(32,true),(16,true),(11,true),(71,true),(2,false)],[2931,1369,1133,590]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(14,false),(25,false),(35,false),(11,true),(71,true),(2,false)],[2931,102,2859,460,420,253,773,930,216,1292,1111,437,2932,40,1174,2933,586,950,359]⟩))
          (.leaf (⟨[(12,true),(23,false),(53,true),(16,true),(35,false),(71,true),(2,false)],[2859,253,1279,428]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(44,false),(13,false),(26,true),(34,true),(16,true),(35,false),(71,true)],[1457,1139,1210]⟩))
          (.leaf (⟨[(53,true),(14,false),(25,false),(35,false),(11,true),(71,true),(2,false)],[2934,2931,102,2859,1111,2935,228,942,777,149,2820,40,1051,2936,1078,576,235]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(14,false),(25,false),(35,false),(11,true),(71,true),(2,false)],[2934,2931,102,2859,253,971,620,114,432,1277]⟩))
          (.leaf (⟨[(13,true),(8,true),(12,false),(53,false),(34,true),(16,true),(14,false),(11,true),(71,true),(2,false)],[2931,2859,257,114,149,179,1059,1063,2820,284,2889,478,516,857]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(25,false),(35,false),(11,true),(71,true),(2,false)],[2931,2859,102,2934,2937,2938,228,257,114,2939,40,1174,401]⟩))
          (.fork 1
            (.leaf (⟨[(13,true),(23,true),(53,false),(12,true),(32,true),(8,true),(5,false),(2,false)],[2859,185,871,496]⟩))
            (.leaf (⟨[(24,true),(22,false),(13,false),(53,false),(26,false),(12,true),(52,false),(25,false),(35,false),(5,false),(11,true),(3,true)],[2548,23,766]⟩))))))

private def steps080 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(34,false),(25,false),(35,false),(11,true),(71,true),(2,false)],[2859,460,2931,420,773,2940,225,253,39,221,1128,346,2941,274,7,2942,586,1016,841]⟩))
          (.leaf (⟨[(13,true),(23,false),(53,true),(26,true),(8,true),(14,true),(25,false),(5,false),(11,true),(71,true)],[1335,81,492]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(25,false),(35,false),(11,true),(71,true),(2,false)],[2940,2931,2859,460,420,225,773,2943,972,1280,437,775,2944,894,1001,1234,2821,1460,568,1357]⟩))
          (.leaf (⟨[(12,true),(25,false),(35,false),(11,true),(71,true),(2,false)],[2945,2940,2931,2859,971,1283,622,432,255,209,213,620,1128,2941,1332,1066,717]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(43,false),(13,true),(53,true),(12,false),(35,false),(11,true),(71,true)],[1111,1003,1224]⟩))
          (.leaf (⟨[(13,true),(53,true),(25,false),(35,false),(11,true),(71,true),(2,false)],[2946,2940,2931,2859,1335,2947,492,155,281,428]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(7,true),(32,false),(26,true),(53,true),(14,true),(35,false),(5,false),(11,true),(71,true)],[1091,635,762]⟩))
          (.leaf (⟨[(23,true),(53,true),(25,false),(35,false),(11,true),(71,true),(2,false)],[2948,2946,2945,2940,2931,2859,1111,974,66,1119,1445,719,2722,218,1158,1160,713,2949,448,540,683]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,false),(53,true),(25,false),(35,false),(11,true),(71,true),(2,false)],[2950,2948,2946,2945,2940,2859,974,928,66,1119,775,719,1224,2821,948,576,683]⟩))
          (.leaf (⟨[(24,true),(43,true),(31,false),(22,true),(16,true),(13,false),(53,true),(14,true),(35,false),(11,true)],[1091,1021,1206]⟩)))
        (.fork 1
          (.leaf (⟨[(26,false),(53,true),(25,false),(35,false),(11,true),(71,true),(2,false)],[2951,2950,2948,2946,2945,2940,2931,2859,432,906,1289,775,865,1064,989,2952,962,576,235]⟩))
          (.leaf (⟨[(32,false),(53,true),(25,false),(35,false),(11,true),(71,true),(2,false)],[2940,2953,1119,2951,2950,2948,2946,2945,2931,428,1158,870,156,725,349,2952,1428,568,1245]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,true),(52,false),(16,true),(53,true),(14,true),(5,false),(11,true),(2,false)],[1343,1001,484]⟩))
          (.leaf (⟨[(53,true),(25,false),(35,false),(11,true),(71,true),(2,false)],[2946,2945,2940,2931,2859,2948,2950,2951,2953,1119,2954,775,2955,2936,576,568,751,1571,1198]⟩)))
        (.fork 1
          (.leaf (⟨[(16,false),(53,false),(12,false),(14,true),(25,false),(35,false),(11,true),(71,true)],[974,1284,1119]⟩))
          (.fork 1
            (.leaf (⟨[(13,true),(16,true),(53,false),(34,true),(14,true),(25,false),(35,false),(5,false),(11,true),(3,true)],[179,670,1163,885,490]⟩))
            (.leaf (⟨[(26,false),(16,true),(53,false),(14,true),(25,false),(35,false),(5,false),(2,false)],[2859,622,432,213]⟩))))))

private def steps081 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(35,false),(11,true),(71,true),(2,false)],[2931,2859,2940,2945,2946,2956,2957,2958,2959,1119,1123,608,257,149,282,719,2936,586,576,799]⟩))
          (.leaf (⟨[(24,true),(31,true),(22,false),(53,true),(12,true),(25,true),(11,true),(71,true),(2,false)],[2931,1515,879,472]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(13,true),(53,true),(12,true),(14,false),(35,false),(11,true),(71,true),(2,false)],[2960,1055,2859,31,2931,464,730,39,1059,7,734,2961,90,516,171]⟩))
          (.leaf (⟨[(24,true),(34,true),(16,false),(53,true),(7,false),(12,true),(25,true),(5,false),(71,true)],[1515,951,320]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(16,false),(53,true),(12,true),(14,false),(35,false),(11,true),(71,true),(2,false)],[2859,2960,31,2931,2962,895,889,2963,90,1402,1303]⟩))
          (.leaf (⟨[(16,false),(53,true),(12,true),(14,false),(35,false),(11,true),(71,true),(2,false)],[2859,2960,31,2931,100,2964,40,278,1487]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(12,true),(2,false),(14,false),(35,false),(11,true),(71,true)],[2965,1111,2935]⟩))
          (.leaf (⟨[(12,true),(14,false),(35,false),(11,true),(71,true),(2,false)],[2960,2931,2859,31,2966,790,971,612,432,927]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(7,false),(23,true),(17,true),(16,false),(53,true),(25,true),(5,false),(71,true)],[1515,1105,320]⟩))
          (.leaf (⟨[(16,false),(13,true),(53,true),(14,false),(35,false),(11,true),(71,true),(2,false)],[2960,1055,2931,2967,228,1224,1059,114,942,432,151,1061,2968,90,1406,1273]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(53,true),(14,false),(35,false),(11,true),(71,true),(2,false)],[2931,2967,228,2960,2859,2969,1111,942,2899,469]⟩))
          (.leaf (⟨[(13,false),(8,true),(12,false),(14,false),(25,true),(5,false),(71,true),(2,false)],[2859,40,557,158,389,713,278]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(35,false),(11,true),(71,true),(2,false)],[2960,2931,2859,2967,228,2971,1055,2970,496,1168,2904,389,790]⟩))
          (.leaf (⟨[(12,true),(35,false),(11,true),(71,true),(2,false)],[2960,2972,1115,2931,2859,31,790,925,971,432]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(35,false),(11,true),(71,true),(2,false)],[2973,2960,2972,1115,2931,1055,496,1061,995,1280,1284,2820,925,432]⟩))
          (.fork 1
            (.leaf (⟨[(52,true),(34,false),(35,false),(11,true),(71,true),(2,false)],[2974,2973,2960,2972,1115,2931,1119,432,906,989,1232,2852,586,962,1135]⟩))
            (.leaf (⟨[(34,false),(35,false),(11,true),(71,true),(2,false)],[2973,2960,2972,1115,2931,790,2975,788,1280,151]⟩))))))

private def steps082 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(11,true),(71,true),(2,false)],[2931,2859,2960,2972,1115,2973,2974,2976,925,156,1170,719]⟩))
          (.leaf (⟨[(14,false),(53,true),(12,true),(11,true),(71,true),(2,false)],[2977,935,967,2931,2859,102,2877,1285,253,2820,620]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(12,true),(11,true),(71,true),(2,false)],[2977,967,2931,2859,2978,1287,1283,221,420,620,937]⟩))
          (.leaf (⟨[(24,true),(26,true),(8,false),(14,false),(12,true),(35,true),(5,false),(11,true)],[955,963,328]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(14,false),(12,true),(11,true),(71,true),(2,false)],[2979,2977,967,2859,2931,102,253,608,1227,1231,548,899,1223,360,1277,114,2980,586,1398,1203]⟩))
          (.leaf (⟨[(14,false),(12,true),(11,true),(71,true),(2,false)],[2977,967,2931,2859,102,253,2981,40,286,899]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(12,true),(11,true),(71,true),(2,false)],[2979,2859,2977,967,2982,1287,608,253,2931,39,622,255,1128,1227,185,193,2941,484,1685,660,869,955,807,372]⟩))
          (.leaf (⟨[(12,true),(11,true),(71,true),(2,false)],[2977,2931,2859,967,2979,2982,1287,608,253,39,622,255,2983,66,1332,723]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,false),(25,false),(14,false),(11,true),(71,true),(2,false)],[2931,102,2984,2977,2859,930,2877,969,179,1235,504]⟩))
          (.leaf (⟨[(24,true),(26,true),(32,true),(8,false),(17,false),(16,true),(35,true),(5,false),(71,true)],[1443,1139,332]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(25,false),(14,false),(11,true),(71,true),(2,false)],[2931,102,2985,1111,2984,2977,2859,1231,158,179,191,309,420,216,114,2986,586,1398,841]⟩))
          (.leaf (⟨[(25,false),(14,false),(11,true),(71,true),(2,false)],[2984,2977,2931,2859,102,2985,1111,2987,40,1051,1170,286,921,933,773,1280]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(13,true),(53,true),(14,false),(11,true),(71,true),(2,false)],[2988,1055,2984,2977,2931,2859,216,781,471,69,2922,114,90,538,247]⟩))
          (.leaf (⟨[(34,true),(53,true),(25,true),(14,false),(35,true),(5,false),(11,true),(2,false)],[2859,965,1451,114,112,469]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(14,false),(11,true),(71,true),(2,false)],[2988,2984,2977,2931,2859,2990,216,2989,781,40,1162,1415]⟩))
          (.fork 1
            (.leaf (⟨[(44,false),(14,false),(11,true),(71,true),(2,false)],[2991,2988,2984,2977,2931,496,1168,1415]⟩))
            (.leaf (⟨[(24,true),(17,true),(43,false),(34,false),(13,false),(25,true),(35,true),(71,true)],[1459,1137,1186]⟩))))))

private def steps083 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(11,true),(71,true),(2,false)],[2984,2977,2931,2859,2988,2991,2992,1055,40,2971,1051,1419,348,471,721,114,2993,586,90,1135]⟩))
          (.leaf (⟨[(34,false),(31,false),(13,true),(25,false),(14,true),(5,false),(2,false)],[2859,420,384,155]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(52,false),(22,true),(13,true),(53,true),(25,false),(14,true),(11,true)],[1007,1091,983,1518]⟩))
          (.leaf (⟨[(13,true),(53,true),(25,false),(11,true),(71,true),(2,false)],[2994,2984,2977,2931,2859,1175,1335,2995,1295,892,1007,1001,548,552,777,793,2996,1428,574,803]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(53,true),(25,false),(11,true),(71,true),(2,false)],[2997,2994,2984,2977,2931,420,894,937,1291,1001,1066]⟩))
          (.leaf (⟨[(53,true),(25,false),(11,true),(71,true),(2,false)],[2994,2977,2859,2997,2998,1295,66,723,719,548,1066,777,725,937,1160]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(13,true),(25,false),(14,true),(35,true),(5,false),(11,true),(2,false)],[2859,420,2995,937,155,1177,867,504]⟩))
          (.leaf (⟨[(24,true),(31,false),(52,true),(23,true),(32,false),(13,true),(53,false),(14,true),(71,true)],[985,1511,1530]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,false),(26,false),(34,true),(53,false),(5,false),(71,true),(2,false)],[2859,586,598,799]⟩))
          (.leaf (⟨[(44,false),(42,false),(32,false),(7,true),(26,false),(53,false),(35,true),(71,true),(2,false)],[528,1538,803]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(16,false),(26,false),(13,true),(25,false),(11,true),(71,true),(2,false)],[2931,2999,2977,2994,3000,3002,622,2984,2859,928,985,3003,719,715,1668,648]⟩))
          (.leaf (⟨[(16,false),(26,false),(13,true),(25,false),(11,true),(71,true),(2,false)],[2931,2999,2977,2994,3000,3002,2984,3004,1289,1165,913,1128,1180,985]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(13,true),(25,false),(11,true),(71,true),(2,false)],[2931,2977,2994,3000,2999,2859,3002,3005,945,1133,1291,179,648,1432,985]⟩))
          (.leaf (⟨[(13,true),(25,false),(11,true),(71,true),(2,false)],[2999,2994,2984,2977,2931,2859,3000,3006,937,1119,969,1059,928,484,1009,1685,799,1035,510]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(43,false),(44,true),(17,true),(22,true),(32,true),(34,false),(13,false),(14,true),(11,true)],[913,1045,1186]⟩))
          (.fork 1
            (.leaf (⟨[(34,false),(25,false),(11,true),(71,true),(2,false)],[3007,2999,2994,2984,2977,2931,420,894,937,1291,622,972,1066,66,1049,3008,586,1016,841]⟩))
            (.leaf (⟨[(16,false),(26,false),(34,true),(13,false),(25,false),(71,true),(2,false)],[2859,66,1066,719]⟩))))))

private def steps084 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(25,false),(11,true),(71,true),(2,false)],[3009,3007,2999,2994,2984,2977,2931,2859,622,3010,1291,259,156,1064,723]⟩))
          (.leaf (⟨[(25,false),(11,true),(71,true),(2,false)],[2994,2984,2977,2931,2859,3007,3011,937,1119,156,1158,723]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(11,true),(71,true),(2,false)],[2994,3012,1115,2984,2977,2931,2859,1055,496,1061,995,1280,925,2841,230,3002,469]⟩))
          (.leaf (⟨[(17,true),(32,false),(34,false),(11,true),(71,true),(2,false)],[2977,2859,3013,2984,2931,156,723,2994,3012,1115,1121,2993,586,916,1135]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(52,true),(43,false),(34,false),(13,false),(25,true),(14,true),(35,true),(71,true)],[1459,1079,1186]⟩))
          (.leaf (⟨[(32,false),(34,false),(11,true),(71,true),(2,false)],[3013,2994,3012,1115,2984,2977,2931,2859,156,723,1158,3014,1172,230,727,3015,586,440,701]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(34,false),(11,true),(71,true),(2,false)],[2994,2977,3016,1291,3013,3012,1115,2984,2931,1459,1184,1503,496,1198,1497]⟩))
          (.leaf (⟨[(34,false),(11,true),(71,true),(2,false)],[3013,2994,3012,1115,2977,2931,2859,3016,1447,1291,3017,586,1135,54,1080,723,1567,1186]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(71,true),(2,false)],[2859,2931,2984,2994,3012,1115,3013,3018,925,156,1170,719]⟩))
          (.leaf (⟨[(35,false),(32,true),(34,false),(5,true),(13,true),(25,false),(71,true),(2,false)],[3019,2859,964,460,189,231,0,24,311]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(5,true),(14,false),(13,true),(25,false),(71,true),(2,false)],[3019,2859,924,3020,783,787,96]⟩))
          (.leaf (⟨[(24,true),(17,true),(44,false),(26,true),(32,false),(53,false),(34,true),(13,true),(71,true)],[1457,1041,1538]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(26,true),(32,false),(53,false),(34,true),(14,false),(13,true),(71,true),(2,false)],[3019,108,2859,1223,253,1000,1342,401,173,1178,3022,1090,120,241]⟩))
          (.leaf (⟨[(35,false),(5,true),(14,false),(13,true),(25,false),(71,true),(2,false)],[3021,3019,2859,779,108,785,936,3023,926,934,2884,627,1090,799,126,179,1345,512]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(14,false),(13,true),(25,false),(71,true),(2,false)],[3019,2859,3021,779,108,785,3024,783,926,96,1112,255]⟩))
          (.fork 1
            (.leaf (⟨[(34,false),(14,false),(13,true),(25,false),(71,true),(2,false)],[3019,3025,104,2859,102,177,420,384,775,311,110]⟩))
            (.leaf (⟨[(14,false),(13,true),(25,false),(71,true),(2,false)],[3019,2859,3025,104,102,177,3026,179,158,1223,255,74]⟩))))))

private def steps085 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(34,false),(5,true),(13,true),(25,false),(71,true),(2,false)],[3027,2859,153,384,155,3019,964,460,343,285,283,341,24,416,1544,3001,1460,120,241]⟩))
          (.leaf (⟨[(34,false),(5,true),(13,true),(25,false),(71,true),(2,false)],[2859,3027,153,3019,384,155,3028,783,723,191,926,1376,1382,1112,1052,229,2794,150,138,1430,859]⟩)))
        (.fork 1
          (.leaf (⟨[(17,false),(24,true),(32,false),(35,false),(16,false),(53,false),(31,false),(14,true),(13,true),(25,false),(71,true)],[1298,1128,3001]⟩))
          (.leaf (⟨[(24,true),(32,false),(44,false),(35,false),(16,false),(53,false),(34,true),(31,false),(14,true),(13,true),(25,false),(71,true)],[3030,3022,1454,1422,1390,1384,2786]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(7,false),(12,true),(35,false),(16,false),(53,false),(34,true),(31,false),(14,true),(13,true),(25,false),(11,false),(71,true),(3,true)],[1223,3031,126,161,197,1536]⟩))
          (.leaf (⟨[(32,true),(35,false),(16,false),(34,true),(31,false),(14,true),(13,true),(71,true)],[1289,1165,1238]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(35,false),(34,true),(5,true),(14,true),(13,true),(25,false),(11,false),(71,true),(3,true)],[153,215,3033,779,217,3032]⟩))
          (.leaf (⟨[(35,false),(5,true),(13,true),(25,false),(71,true),(2,false)],[3027,2859,3029,215,779,153,3019,3033,3034,926,934,0,273,3001,954,126,799]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(13,true),(25,false),(71,true),(2,false)],[3027,3019,2859,3029,779,3035,783,227,1112]⟩))
          (.leaf (⟨[(35,false),(32,true),(34,false),(14,true),(25,false),(11,false),(2,false)],[2859,964,460,225]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(7,true),(23,true),(22,true),(43,true),(52,true),(53,false),(44,false),(4,false)],[577,1467,820]⟩))
          (.leaf (⟨[(34,false),(13,true),(25,false),(71,true),(2,false)],[3036,3027,3019,2859,420,2995,155,3037,1231,1177,1175,98,62,496,498,1287,24,3038,586,950,1359]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(35,false),(13,true),(25,false),(71,true),(2,false)],[3039,3036,3027,3019,2859,8,432,1223,1283,496,672,1063,1413,181,3032]⟩))
          (.leaf (⟨[(24,true),(22,true),(8,true),(52,false),(23,true),(44,true),(53,true),(25,false),(2,false)],[601,1477,570]⟩)))
        (.fork 1
          (.leaf (⟨[(35,false),(13,true),(25,false),(71,true),(2,false)],[3039,3036,3027,3019,2859,3040,1289,155,1165,110,74,492,2604,1339,32,490,3041,954,514,799]⟩))
          (.fork 1
            (.leaf (⟨[(12,true),(35,true),(34,true),(5,false),(14,true),(13,true),(71,true),(2,false)],[3019,2859,1223,1283,1227,110,838,255]⟩))
            (.leaf (⟨[(13,true),(25,false),(71,true),(2,false)],[3019,2859,3027,3036,3039,3042,3043,8,1289,155,1177,74]⟩))))))

private def steps086 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,false),(31,true),(34,false),(5,true),(14,false),(13,false),(25,false),(3,true)],[930,894,365]⟩))
          (.leaf (⟨[(35,false),(12,true),(32,true),(34,false),(5,true),(25,false),(11,false),(2,false)],[964,460,231]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(5,true),(14,false),(25,false),(71,true),(2,false)],[3044,3019,2859,924,888,3045,3046,783,787,96]⟩))
          (.leaf (⟨[(35,false),(32,false),(53,false),(34,true),(14,false),(13,false),(25,false),(11,false),(71,true),(3,true)],[1176,1174,719,715,68]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(14,false),(25,false),(71,true),(2,false)],[3044,3019,2859,3047,779,108,785,3048,783,96,1112,926,255]⟩))
          (.leaf (⟨[(24,true),(31,true),(32,true),(22,true),(14,false),(11,false),(2,false)],[2859,1369,377,84]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(14,false),(25,false),(71,true),(2,false)],[3044,3049,40,102,3019,104,2859,420,888,775,110,108,255,3050,586,950,359]⟩))
          (.leaf (⟨[(24,true),(44,true),(26,true),(53,true),(22,true),(16,true),(5,false),(71,true),(2,false)],[3019,1139,1477,86]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,false),(34,true),(16,true),(5,false),(14,false),(11,false),(2,false)],[2859,90,92,235]⟩))
          (.leaf (⟨[(8,false),(24,true),(16,true),(5,false),(14,false),(13,false),(71,true),(2,false)],[40,3019,108,116,72,3052]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(25,false),(71,true),(2,false)],[3044,3019,2859,3049,104,102,3051,3053,3054,257,253,110,8,775]⟩))
          (.leaf (⟨[(12,true),(31,true),(5,true),(25,false),(71,true),(2,false)],[3055,3044,3019,159,66,341,1219,72]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(5,true),(25,false),(71,true),(2,false)],[3055,3044,3019,2859,888,3056,24,894,343,365,964,922,783]⟩))
          (.leaf (⟨[(5,true),(25,false),(71,true),(2,false)],[3055,3044,3019,2859,3057,779,215,66,3010,719,72,1002,1336,785,725,619,1170,1172,64,60,2786,1030,120,241]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(25,false),(71,true),(2,false)],[3058,3055,3044,3019,420,888,3037,1291,66,98,727,1287,24]⟩))
          (.fork 1
            (.leaf (⟨[(12,true),(25,false),(71,true),(2,false)],[3059,3058,3055,3044,3019,2859,1283,110,1289,255,68,60,719,175,1217,496,72,1002,1336,2786,586,120,241]⟩))
            (.leaf (⟨[(25,false),(71,true),(2,false)],[3019,2859,3044,3055,3058,3059,3060,8,1289,110,775,150,68,60,725,777,729,719,900,98,2936,954,574,799]⟩))))))

private def steps087 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(52,true),(53,true),(5,true),(14,false),(71,true),(2,false)],[3061,3019,1515,575,84]⟩))
          (.leaf (⟨[(35,false),(53,true),(32,false),(12,true),(34,false),(5,true),(14,false),(13,true),(71,true),(2,false)],[2859,223,3061,3019,936,1292,932,623,211,3062,912,126,169,62,74,1495]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(32,false),(12,true),(34,false),(5,true),(14,false),(13,true),(71,true),(2,false)],[3061,3019,2859,223,3063,783,1227,96,988,1340,1415,565,112,2794,912,138,767]⟩))
          (.leaf (⟨[(32,false),(12,true),(34,false),(5,true),(14,false),(13,true),(71,true),(2,false)],[3061,3019,2859,3064,108,617,253,920]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(32,true),(12,true),(5,true),(13,true),(71,true),(3,true)],[157,1279,775,223,1171,314]⟩))
          (.leaf (⟨[(12,true),(34,false),(5,true),(14,false),(13,true),(71,true),(2,false)],[3061,3019,2859,3065,157,3066,108,617,185,498]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(8,false),(52,false),(26,false),(53,true),(32,false),(12,false),(34,false),(14,false),(13,true),(71,true),(2,false)],[3019,936,3061,2922,902,914,524,1529]⟩))
          (.leaf (⟨[(53,true),(32,false),(34,false),(5,true),(14,false),(13,true),(71,true),(2,false)],[3019,3067,24,3061,2859,623,936,783,922,617,3068,839,665,1156]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(34,false),(5,true),(14,false),(13,true),(71,true),(2,false)],[3019,3067,24,3061,2859,3069,108,938,617,471,934]⟩))
          (.leaf (⟨[(34,false),(5,true),(14,false),(13,true),(71,true),(2,false)],[3061,3019,2859,3067,24,3070,775,425,787,934]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(14,false),(13,true),(71,true),(2,false)],[3061,3019,2859,3071,779,108,785,469,938,895,1223,1000]⟩))
          (.leaf (⟨[(24,true),(8,true),(53,true),(14,false),(71,true),(2,false)],[3061,3019,1515,633,84]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(35,false),(53,true),(32,false),(12,true),(14,false),(13,true),(71,true),(2,false)],[3072,3061,3019,2859,185,672,557,360,3073,90,92,171]⟩))
          (.leaf (⟨[(24,false),(31,true),(4,true),(12,true),(5,false),(14,false),(11,false),(2,false)],[90,92,171]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(8,false),(35,false),(53,true),(32,false),(12,true),(5,false),(14,false),(71,true),(2,false)],[3061,3019,672,674,3075,1515,86,84,171]⟩))
          (.fork 1
            (.leaf (⟨[(35,false),(53,true),(32,false),(12,true),(34,false),(14,false),(13,true),(71,true),(2,false)],[3072,3061,3019,936,3074,788,3076,1489,46,360,3075,1515,1043,86]⟩))
            (.leaf (⟨[(53,true),(32,false),(12,true),(34,false),(14,false),(13,true),(71,true),(2,false)],[3072,3061,3019,2859,3077,1227,660,191,193,114,118,471,975,662,2920,3075]⟩))))))

private def steps088 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,false),(12,true),(14,false),(13,true),(71,true),(2,false)],[3072,3061,3019,2859,110,108,1061,185,496]⟩))
          (.leaf (⟨[(12,true),(34,false),(14,false),(13,true),(71,true),(2,false)],[3072,3061,3019,2859,3079,3078,775,2800,2604,1279,1171,100,1236,3075,1515,917,86]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(14,false),(13,true),(71,true),(2,false)],[3072,3061,3019,2859,3080,24,8,775,425,108,922,773]⟩))
          (.leaf (⟨[(12,true),(14,false),(13,true),(71,true),(2,false)],[3081,3072,3061,3019,2859,895,3079,46,179,181,98,100,2963,777,1451,3075,392]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(53,true),(32,true),(34,true),(5,false),(14,false),(71,true),(2,false)],[3061,3019,2859,1453,775,116,96,777]⟩))
          (.leaf (⟨[(14,false),(13,true),(71,true),(2,false)],[3019,2859,3072,3081,3082,8,3083,110,108,257,773,98]⟩)))
        (.fork 1
          (.leaf (⟨[(24,true),(23,true),(32,false),(34,false),(53,true),(14,true),(13,true),(25,true),(71,true)],[1335,1515,985,1524]⟩))
          (.leaf (⟨[(35,false),(7,true),(53,true),(12,true),(5,true),(13,true),(71,true),(2,false)],[3061,623,3084,2859,209,3066,223,221,779,3019,1448,3085,448,138,205]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(35,true),(52,false),(43,false),(53,true),(31,false),(25,true),(71,true)],[1515,1459,1522]⟩))
          (.leaf (⟨[(7,true),(53,true),(12,true),(5,true),(13,true),(71,true),(2,false)],[2859,3066,223,3084,1335,221,779,153,3061,3019,209,3086,3087,132,138,1261,161,1524]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(12,true),(5,true),(13,true),(71,true),(2,false)],[2859,3084,153,3061,779,221,1335,223,3066,3088,416,734,3085,440,132,1271]⟩))
          (.leaf (⟨[(8,true),(32,false),(34,false),(5,true),(14,true),(25,true),(11,false),(71,true)],[341,617,920]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(35,true),(52,false),(43,false),(4,true),(7,true),(32,false),(25,true),(71,true)],[1459,513,1526]⟩))
          (.leaf (⟨[(32,false),(34,false),(12,true),(5,true),(13,true),(71,true),(2,false)],[3089,2859,3084,153,3061,3019,3090,792,668,343,279,209,1296,1540,3091,584,138,327]⟩)))
        (.fork 1
          (.leaf (⟨[(8,true),(32,true),(34,false),(5,true),(14,true),(13,true),(71,true),(3,true)],[153,341,225,287,1236]⟩))
          (.fork 1
            (.leaf (⟨[(7,true),(8,false),(32,true),(5,true),(14,true),(13,true),(71,true),(3,true)],[155,343,279,213,312]⟩))
            (.leaf (⟨[(24,true),(26,true),(43,true),(44,true),(8,false),(13,true),(71,true),(2,false)],[3061,3019,1505,1043,128]⟩))))))

private def steps089 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(12,true),(5,true),(13,true),(71,true),(2,false)],[3089,2859,3084,153,3061,3019,3092,155,3093,3094,380,732,1061,995,828,612,3095,440,138,205]⟩))
          (.leaf (⟨[(12,true),(5,true),(13,true),(71,true),(2,false)],[2859,3084,153,3061,3019,3089,3096,427,895,1386,227,229,2797,584,138,197]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(5,true),(13,true),(71,true),(2,false)],[3084,2859,3019,153,3097,0,155,3061,24,3090,343,279,273,32,1280,3087,914,138,757]⟩))
          (.leaf (⟨[(24,true),(35,true),(34,true),(12,false),(71,true),(2,false)],[3061,3019,2859,1459,447,16]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(13,true),(71,true),(2,false)],[3084,3061,3019,2859,153,3097,0,155,3098,779,427,938,934,469,227,3099,914,138,265]⟩))
          (.leaf (⟨[(24,true),(32,false),(8,false),(53,true),(34,false),(13,true),(71,true),(2,false)],[3100,3084,3061,3019,1515,3085,86,118,1137]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(53,true),(34,false),(12,true),(13,true),(71,true),(2,false)],[3084,1335,2859,221,3100,3019,660,3101,408,1259,167,128]⟩))
          (.leaf (⟨[(53,true),(34,false),(12,true),(13,true),(71,true),(2,false)],[3100,3084,3019,2859,3102,155,2604]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(12,true),(13,true),(71,true),(2,false)],[3100,3084,3061,3019,2859,3103,110,1121,1061,255,496,790,416,1177]⟩))
          (.leaf (⟨[(12,true),(13,true),(71,true),(2,false)],[3100,3084,3061,3104,895,1223,1283,496]⟩)))
        (.fork 1
          (.leaf (⟨[(7,true),(13,true),(71,true),(2,false)],[3019,3105,3084,2859,3100,8,155,0,3061,775,425,715,498]⟩))
          (.leaf (⟨[(24,true),(53,true),(52,false),(43,false),(34,true),(4,false),(25,true),(71,true),(3,true)],[1515,447,810]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(71,true),(2,false)],[3061,3019,2859,3084,3100,3105,8,155,0,3106,24,1289,1165,1163,110,1175,32,3107,568,954,749]⟩))
          (.leaf (⟨[(43,true),(17,false),(53,true),(14,false),(5,true),(71,true),(2,false)],[3108,3061,3019,831,42,74,1495]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(14,false),(5,true),(34,false),(12,true),(71,true),(2,false)],[3108,3019,2859,223,3109,60,1164,775]⟩))
          (.fork 1
            (.leaf (⟨[(14,false),(5,true),(34,false),(12,true),(71,true),(2,false)],[3108,3061,3019,2859,3110,108,617,253,1002,42,1294,920,673]⟩))
            (.leaf (⟨[(32,false),(17,false),(53,true),(14,true),(34,false),(12,true),(71,true),(2,false)],[3061,3019,3108,2859,221,72,76,1489,1169,866,1160,1487,1127,1232,80,3087,1040,132,163]⟩))))))

private def steps090 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(23,false),(26,true),(43,true),(53,true),(13,false),(25,true),(11,false),(71,true)],[1515,1501,978]⟩))
          (.leaf (⟨[(53,true),(5,true),(34,false),(12,true),(71,true),(2,false)],[3111,3108,3061,3019,2859,221,223,72,1169,3112,775,1279,667,60,148,1495,3113,876,56,205]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(53,false),(14,true),(5,true),(34,false),(71,true),(2,false)],[3108,3061,3019,2859,3090,72,792,343,715,1172]⟩))
          (.leaf (⟨[(24,true),(43,true),(26,true),(8,true),(71,true),(2,false)],[3108,3061,3019,633,1501,48]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(8,true),(32,true),(53,false),(14,true),(5,true),(12,true),(71,true),(2,false)],[3108,3061,3019,2859,341,617,225,773,1130,990,561,3116,1088,56,197]⟩))
          (.leaf (⟨[(42,false),(17,false),(53,false),(14,true),(12,true),(71,true),(2,false)],[3108,3019,2859,48,1320,197]⟩)))
        (.fork 1
          (.leaf (⟨[(17,false),(8,false),(53,false),(14,true),(12,true),(71,true),(2,false)],[3019,3108,72,3061,2859,3118,1503,584,138,197]⟩))
          (.leaf (⟨[(24,true),(26,true),(17,true),(44,true),(14,true),(13,false),(25,true),(11,false),(71,true)],[1121,1101,1503,978]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(34,false),(12,true),(71,true),(2,false)],[3108,3061,3019,2859,3111,3114,3115,3117,72,3119,227,343,1121,1277,1179,1448,734,392,1071,3120,584,126,197]⟩))
          (.leaf (⟨[(32,false),(53,true),(14,false),(34,false),(12,true),(71,true),(2,false)],[3108,3121,40,3019,2859,1164,1487,42,920,175]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(14,false),(34,false),(12,true),(71,true),(2,false)],[3108,3121,40,2859,3122,775,1279,278,100,1487]⟩))
          (.leaf (⟨[(24,true),(23,true),(52,true),(43,true),(8,true),(71,true),(2,false)],[3108,3061,3019,633,1471,48]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(34,false),(12,true),(71,true),(2,false)],[3121,3108,3019,2859,3123,110,108,255,253,278,96,100,1217,3124,90,2468]⟩))
          (.leaf (⟨[(32,false),(53,true),(34,false),(12,true),(71,true),(2,false)],[3125,3019,3108,2859,221,72,1169,3061,3112,866,1121]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(34,false),(12,true),(71,true),(2,false)],[3125,3121,3108,3019,2859,221,72,1169,3126,775,1279,60,380,106,1487]⟩))
          (.fork 1
            (.leaf (⟨[(34,false),(12,true),(71,true),(2,false)],[3108,3061,3019,2859,3121,3125,3127,110,1121,1002,44,187]⟩))
            (.leaf (⟨[(53,true),(14,false),(12,true),(71,true),(2,false)],[3128,3108,3061,3019,2859,779,3083,40,391,44,1451,1487,1176,2756,62,3053]⟩))))))

private def steps091 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(12,true),(71,true),(2,false)],[3128,3108,3061,3019,2859,3129,108,469,253,1006,1116,391,42,62,617,3124,3002]⟩))
          (.leaf (⟨[(12,true),(71,true),(2,false)],[3108,3061,3019,2859,3128,3130,931,1283,1002,719,44,215,62,1221,717,3119]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(53,true),(14,false),(71,true),(2,false)],[3131,3108,3061,3019,2859,24,775,8,1164,623,831,80,42,625]⟩))
          (.leaf (⟨[(53,true),(14,false),(71,true),(2,false)],[3131,3019,2859,3132,779,8,3083]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(71,true),(2,false)],[3131,3108,3061,3019,2859,3133,108,2971,617,1002,42,934,557,719,723,886]⟩))
          (.leaf (⟨[(34,false),(53,true),(71,true),(2,false)],[3134,3131,3108,3061,3019,2859,24,775,8,3090,623,32,80,783,723,1158]⟩)))
        (.fork 1
          (.leaf (⟨[(53,true),(71,true),(2,false)],[3134,3131,3108,3061,3019,2859,3135,779,8,775,1289,1453,60,78,1551,723,391,898]⟩))
          (.leaf (⟨[(5,true),(34,false),(71,true),(2,false)],[3019,3131,24,3136,3134,3061,2859,3115,787,425,934]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(71,true),(2,false)],[3136,3134,3131,3108,3061,3019,2859,24,3137,110,8,1121,1002,934,44,922,715,723,2993,586,876,1567]⟩))
          (.leaf (⟨[(5,true),(34,true),(53,false),(14,true),(12,false),(13,false),(25,true),(11,false),(71,true),(3,true)],[427,215,1002,934,783,1419,992]⟩)))
        (.fork 1
          (.leaf (⟨[(71,true),(2,false)],[2859,3019,3061,3108,3131,3134,3136,3138,3139,110,8,1289]⟩))
          (.leaf (⟨[(5,true),(11,true),(34,false),(53,true),(14,false),(12,true),(2,false)],[3140,2438,2859,223,15,1228,112,1288,42,669]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(34,false),(53,true),(14,false),(12,true),(2,false)],[3140,2438,2859,3141,40,2520,7,1338,550,284,1113]⟩))
          (.leaf (⟨[(11,false),(53,true),(14,false),(12,true),(2,false)],[3140,2438,2108,2859,2547,1054,72,1338,241,1517,90,1042,621]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(53,true),(14,false),(12,true),(2,false)],[3143,3140,2438,2108,2859,223,15,112,42,241,7,819,986]⟩))
          (.fork 1
            (.leaf (⟨[(53,true),(14,false),(12,true),(2,false)],[3140,2438,2859,3143,3142,3144,40,2520,7,887,1338,554,276,1117]⟩))
            (.leaf (⟨[(23,false),(11,true),(14,false),(12,true),(2,false)],[3140,2438,3145,1334,2108,2859,606,42,31,7,1120,994,1006,243,655,39,959,768]⟩))))))

private def steps092 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(14,false),(12,true),(2,false)],[3140,2438,3145,1334,2108,2859,3146,15,40,610,2520,7,887,891,1544,286,284,927,241,1085,1148]⟩))
          (.leaf (⟨[(14,false),(12,true),(2,false)],[3140,2438,2108,2859,3145,1334,3147,2547,1114,108,1002,241,1330,1324,1469]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(53,true),(12,true),(2,false)],[3140,2108,3148,1259,2859,221,2438,1091,448,935,604,209,1285,64,316,2520]⟩))
          (.leaf (⟨[(53,true),(12,true),(2,false)],[3148,3140,2438,2859,221,3149,2547,72]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(11,true),(12,true),(2,false)],[3150,3148,3140,2859,15,606,31,217,209,1450,604,229]⟩))
          (.leaf (⟨[(11,true),(12,true),(2,false)],[3150,3148,3140,2438,2108,2859,3151,610,31,606,931,790,1263,955,568,858,584,927,243,1172,1320,689]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(2,false)],[3140,2438,2108,2859,3148,3150,3152,2547,1054,72,1002,241,931,1324,749,197,1550,48,1469]⟩))
          (.leaf (⟨[(34,false),(5,true),(11,true),(53,true),(14,false),(2,false)],[2859,3140,2108,755,3153,2438,1222,2520,665,882,1228,1150,1089]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(52,false),(25,false),(14,false),(71,false)],[2438,1338,994,2520]⟩))
          (.leaf (⟨[(44,false),(8,false),(25,false),(5,true),(53,true),(14,false),(2,false)],[3140,3155,2859,2108,755,2438,550,548,819,655,1152]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(34,true),(5,true),(53,true),(14,false),(2,false)],[2859,3140,2108,755,2438,3155,777,3156,2520,665,556,1150,823]⟩))
          (.leaf (⟨[(5,true),(11,true),(53,true),(14,false),(2,false)],[3153,3140,2108,2859,755,3154,3157,427,918,1517,1461,1286]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,false),(53,true),(14,false),(2,false)],[3153,3140,2438,2859,40,2520,1222,1338,286,777]⟩))
          (.leaf (⟨[(53,true),(14,false),(2,false)],[3153,3140,2438,2108,2859,3159,755,3158,16,2547,751,1054,1338,912,1517]⟩)))
        (.fork 1
          (.leaf (⟨[(31,false),(5,true),(14,false),(2,false)],[3153,3140,3160,1282,2438,1334,2108,2859,1174,1168,759,1561,1150]⟩))
          (.fork 1
            (.leaf (⟨[(5,true),(14,false),(2,false)],[3153,3140,3160,1282,2438,1334,2108,2859,3161,653,1286,1338,3155,1461,759,717,584]⟩))
            (.leaf (⟨[(14,false),(2,false)],[3153,3140,2438,2859,3160,1282,3162,40,610,2520,391,1168,1338,42,1379]⟩))))))

private def steps093 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(5,true),(53,true),(2,false)],[2859,3140,2108,755,3163,3153,2438,1091,882,2520,47,1222,54,215,329,308]⟩))
          (.leaf (⟨[(5,true),(53,true),(2,false)],[3163,3153,3140,2438,2108,2859,755,3164,2547,16,1222,72,751,331,777,1276]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(24,false),(5,false),(2,false)],[3163,3153,3140,2438,2108,2859,1222,2520,882,695,156,180,478,213,749,308]⟩))
          (.leaf (⟨[(8,true),(44,false),(24,false),(53,true),(2,false)],[3165,3166,3140,2108,2859,777,614,834,469,1502,574,689,751,535,360]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(8,false),(44,false),(34,true),(24,false),(2,false)],[524,3140,2859,548,632,679]⟩))
          (.leaf (⟨[(44,false),(11,true),(53,true),(2,false)],[3165,3163,3140,2108,1091,3166,3153,2438,2859,3167,524,3168,925,156,408,391,681,546]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(53,true),(2,false)],[3165,3163,3153,3140,2438,2108,2859,1091,3166,3169,2520,882,1573,695,274,2955]⟩))
          (.leaf (⟨[(53,true),(2,false)],[3153,3140,2438,2859,3165,3170,2547,8,1222,1054,72,1453,777,614]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(11,true),(5,true),(2,false)],[3171,3163,3153,3140,2438,2108,2859,1222,2520,894,105,180,285,695,823,1256]⟩))
          (.leaf (⟨[(11,true),(5,true),(2,false)],[3171,3163,3153,3140,2438,2859,3172,215,1278,925,66,47,661,1062,544,117]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(2,false)],[3171,3153,3140,2438,2859,3173,2547,1222,1054,1002,427]⟩))
          (.leaf (⟨[(34,false),(2,false)],[3171,3140,3174,610,3163,3153,2438,2108,2859,1222,3166,2520,1505,1226,830,484,699,1079,1182]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(2,false)],[3175,3171,3140,3174,610,3153,2438,2108,2859,156,1170,391,695,360,882,2110]⟩))
          (.leaf (⟨[(2,false)],[2859,3140,2438,3163,3171,3174,610,3175,3176,925,2547,110,72,225]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(13,true),(14,false),(34,false),(5,true),(71,true),(3,false),(53,true)],[3177,611,111,9,224,73,33,141,1178,1068,1292,258,1,545,2652,615,605,859,49,1480]⟩))
          (.fork 1
            (.leaf (⟨[(62,true),(52,false),(17,true),(22,true),(16,false),(32,true),(12,true),(13,true),(53,true)],[871,1037,1255,1080]⟩))
            (.leaf (⟨[(12,true),(13,true),(14,false),(34,false),(5,true),(71,true),(3,false),(53,true)],[3177,611,3178,924,157,1279,1171,390,361,1420,1236,907,615,3179,1460,698,1041]⟩))))))

private def steps094 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,false),(14,false),(34,false),(5,true),(71,true),(3,false),(53,true)],[3177,611,930,607,30,208,111,615,972]⟩))
          (.leaf (⟨[(32,false),(14,false),(34,false),(5,true),(71,true),(3,false),(53,true)],[3181,3180,154,1164,831]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(34,false),(5,true),(71,true),(3,false),(53,true)],[3177,611,3181,3180,3182,9,1279,888,178,1543,363,996]⟩))
          (.leaf (⟨[(13,true),(34,false),(5,true),(71,true),(3,false),(53,true)],[3177,3183,611,41,1335,390,43,283,281,1380,468,256,716,157,673,615,1378,2813,1460,2185,950]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(34,false),(5,true),(71,true),(3,false),(53,true)],[3177,3184,3183,611,111,109,9,468,188,615,159,2916,446,1428,17]⟩))
          (.leaf (⟨[(62,true),(52,false),(32,false),(12,true),(14,true),(25,false),(5,true),(53,true)],[3177,587,1259,1428]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(34,false),(5,true),(71,true),(3,false),(53,true)],[3177,3184,3183,611,3185,888,159,390,178,361,869,341,2677,932,1287,3186,1084,296,1261]⟩))
          (.leaf (⟨[(34,false),(5,true),(71,true),(3,false),(53,true)],[3177,611,3183,3184,3187,894,497,184,341,178,1066,503]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3188,611,971,111,9,25,470,1124,224,789]⟩))
          (.leaf (⟨[(52,true),(32,false),(11,false),(12,true),(13,true),(14,false),(34,true),(5,true),(71,true),(53,true)],[3177,1223,611,1281,615,1052,936,1227]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(17,true),(23,false),(16,false),(22,true),(26,true),(52,false),(13,true)],[1037,1039,1080]⟩))
          (.leaf (⟨[(22,true),(26,true),(35,false),(43,true),(52,false),(32,false),(44,false),(13,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3188,1063,1487,1413,1298,3191,1266,690,335]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(16,true),(7,false),(4,false),(13,true),(5,true),(71,true),(53,true)],[3177,611,1345,587,512]⟩))
          (.leaf (⟨[(32,false),(4,false),(12,true),(13,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3189,3188,1223,3190,654,1227,936,3192,366,607,212,3193,1266,694,1187]⟩)))
        (.fork 1
          (.leaf (⟨[(52,true),(8,false),(16,false),(32,true),(4,false),(12,true),(13,true),(71,true)],[1159,1277,312]⟩))
          (.fork 1
            (.leaf (⟨[(62,true),(23,false),(52,false),(16,false),(32,true),(12,true),(5,true),(53,true)],[3177,587,1255,1080]⟩))
            (.leaf (⟨[(22,true),(32,true),(4,false),(11,false),(12,true),(13,true),(5,true),(71,true),(3,false),(53,true)],[3177,1279,3188,785,3195,1223,611,361,871,3196,690,694,53,1571,1074]⟩))))))

private def steps095 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(12,true),(13,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3189,3188,1223,3194,1279,785,3195,3197,988,70,1543,417,3196,690,1026,207]⟩))
          (.leaf (⟨[(12,true),(13,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3188,611,1223,3189,3198,283,831,1052]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(16,true),(52,false),(44,true),(4,false),(12,false),(13,true),(5,true),(71,true),(3,false),(53,true)],[3177,497,1345,587,2185,162]⟩))
          (.leaf (⟨[(4,false),(11,true),(13,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,111,3199,3188,611,186,1003,497,73,366,868,1547,1551,208,1124,174,465,3200,1262,240,1363]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(23,false),(17,false),(11,true),(12,false),(14,false),(25,false),(71,true),(3,false)],[3177,224,928,141]⟩))
          (.leaf (⟨[(62,true),(52,true),(23,false),(12,false),(14,false),(34,true),(5,true),(53,true)],[3177,587,1573,918]⟩)))
        (.fork 1
          (.leaf (⟨[(52,true),(23,false),(4,true),(11,true),(12,false),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3188,611,111,3202,785,99,835,1068,3203,240,242,59]⟩))
          (.leaf (⟨[(11,true),(13,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3199,3188,611,111,3201,45,831,3202,785,3204,208,1156,1340,1124,559,2813,918,1466,1571]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(13,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3199,611,3205,30,607,3188,791,942,615,6,497,1063,186,3191,1262,694,1571]⟩))
          (.leaf (⟨[(13,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3188,611,3199,3205,30,791,607,942,615,3206,831,559,988]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(12,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3189,3207,3188,611,154,68,1279,785,417,80,996,615,839,3196,1326,694,1571]⟩))
          (.leaf (⟨[(62,true),(16,true),(31,false),(11,false),(12,true),(13,false),(5,true),(71,true),(53,true)],[3177,587,1301,876]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3207,611,3189,3208,831,996,607,499,720,671,388,176,501,3209,1326,688,475]⟩))
          (.leaf (⟨[(43,false),(12,false),(13,false),(14,false),(25,false),(71,true),(3,false),(53,true)],[3177,172,996,607]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(5,true),(71,true),(3,false),(53,true)],[3177,3188,611,3207,3210,3211,831,154,785,1551,184]⟩))
          (.fork 1
            (.leaf (⟨[(4,false),(13,true),(5,true),(71,true),(3,false),(53,true)],[3177,3212,1335,41,3188,1283,611,6,174,111,109,99,186,560,3200,240,532,1103]⟩))
            (.leaf (⟨[(62,true),(52,false),(23,false),(43,false),(13,true),(14,true),(5,true),(53,true)],[3177,1323,587,1470]⟩))))))

private def steps096 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(11,true),(4,true),(43,false),(13,true),(12,false),(14,true),(25,false),(5,true),(3,false),(53,true)],[3177,281,283,43,41,1068,275,3214,240,1478,87]⟩))
          (.leaf (⟨[(11,true),(13,true),(5,true),(71,true),(3,false),(53,true)],[3177,3212,3213,281,43,1335,3188,1283,611,3215,1339,3214,240,87,1331,1468]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(5,true),(71,true),(3,false),(53,true)],[3177,3188,3212,1283,611,1335,3213,43,283,281,3216,30,890,1052,38,791,273,2813,3214,954]⟩))
          (.leaf (⟨[(62,true),(43,true),(22,false),(31,true),(13,false),(12,false),(5,true),(71,true),(53,true)],[3177,587,1555,882]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(4,false),(5,true),(71,true),(3,false),(53,true)],[3177,3217,3188,3212,1283,111,109,190,186,188,1295,1001,1545,174,3218,240,1366,87]⟩))
          (.leaf (⟨[(4,false),(5,true),(71,true),(3,false),(53,true)],[3177,3217,3188,3212,1283,611,3219,30,791,343,190]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(71,true),(3,false),(53,true)],[3177,611,3188,3212,1283,3217,3220,831,172,343,607,1064,615,503,1158,785,184,188,2813,1036,1470,841]⟩))
          (.leaf (⟨[(16,true),(11,true),(4,false),(12,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3221,141,1111,1279,2623,224,366,1061]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(4,false),(12,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3221,3222,214,276,971,1227,887,402]⟩))
          (.leaf (⟨[(34,false),(4,false),(12,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3221,3223,46,214,1279,1063,660,936,1227]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(12,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3221,3223,46,3224,1223,895,284,104,1005,1281,1229,77,65,504,674,3179,592,694,1457]⟩))
          (.leaf (⟨[(34,false),(11,true),(4,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3221,214,1111,67,426]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(32,true),(52,true),(34,true),(12,true),(14,false),(5,false),(3,false),(53,true)],[1255,1573,202]⟩))
          (.leaf (⟨[(35,true),(11,true),(12,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3225,3226,25,1,3221,1227,193,935,652,662,1281,3227,592,330,57]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3225,3221,1,3226,1223,971,25,3228,470,226,438,67,895,2968,212,376,1406,405]⟩))
          (.fork 1
            (.leaf (⟨[(34,false),(12,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3229,3225,3221,214,1279,67,924]⟩))
            (.leaf (⟨[(12,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3221,3225,3229,3230,1223,181,104,67,895,385,106,2963,212,1451,376,1406,405]⟩))))))

private def steps097 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,true),(11,true),(31,true),(12,false),(13,true),(14,false),(5,false),(71,true)],[3177,141,1231,228]⟩))
          (.leaf (⟨[(16,false),(4,false),(13,true),(14,false),(71,true),(3,false),(53,true)],[3231,3221,158,214,210,174,1229,1541,226]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3231,3221,158,3233,1231,3232,228,226,6,77]⟩))
          (.leaf (⟨[(35,false),(25,false),(16,false),(11,true),(4,true),(12,false),(13,true),(14,false),(5,false)],[228,974,81]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(7,false),(22,true),(43,false),(8,true),(52,true),(34,true),(3,false),(53,true)],[3177,521,1573,676]⟩))
          (.leaf (⟨[(8,true),(17,false),(25,false),(16,false),(11,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3231,3221,210,3234,3226,73,605,829,1068,3202,793,3236,330,1096,57]⟩)))
        (.fork 1
          (.leaf (⟨[(62,false),(22,true),(8,false),(17,false),(11,true),(4,true),(14,false),(5,false)],[328,330,59]⟩))
          (.leaf (⟨[(22,true),(8,false),(17,false),(52,true),(34,true),(11,true),(4,true),(12,false),(14,false),(5,false),(3,false),(53,true)],[3238,1573,202,204,59]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(25,false),(16,false),(11,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3231,3221,210,3234,3226,3237,3239,1068,892,1545]⟩))
          (.leaf (⟨[(62,true),(22,true),(23,false),(17,true),(52,true),(34,true),(13,true),(5,false),(3,false),(53,true)],[1573,1037,414]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(16,false),(11,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3231,3221,210,3234,3226,3240,311,1229,75,1109,388,77,3241,592,690,57]⟩))
          (.leaf (⟨[(16,false),(11,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3234,3226,3231,3221,210,3242,551,889,1113,609,1178,3239,1453,904]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3234,3231,3221,3226,3243,309,63,67,3232,1111,228,652,1382,868,1299,3239]⟩))
          (.leaf (⟨[(13,true),(14,false),(71,true),(3,false),(53,true)],[3177,3221,3231,3244,14,607,30,216,208,609,1451,228]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(11,true),(14,false),(71,true),(3,false),(53,true)],[3177,3221,3245,152,1,154,1279,1543,276]⟩))
          (.fork 1
            (.leaf (⟨[(62,true),(34,false),(44,true),(25,true),(32,true),(31,true),(71,true),(3,false)],[3177,1547,631,1535,738]⟩))
            (.leaf (⟨[(62,false),(8,false),(17,false),(23,false),(16,true),(7,true),(11,true),(14,false),(5,false)],[592,330,127]⟩))))))

private def steps098 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(11,true),(14,false),(71,true),(3,false),(53,true)],[3177,3246,3221,3245,152,154,1543,172,276,3211,607,143,141,3248,631,1531,160]⟩))
          (.leaf (⟨[(34,false),(4,true),(12,false),(11,true),(13,false),(14,false),(5,false),(71,true),(3,false)],[3177,152,214,216,63,727,143,1232]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(14,false),(71,true),(3,false),(53,true)],[3177,3221,3245,152,3246,3249,3250,385,725,3211,228,555,1541,620]⟩))
          (.leaf (⟨[(4,false),(12,true),(14,false),(71,true),(3,false),(53,true)],[3221,3245,152,154,1279,1543,276]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(23,true),(52,false),(8,true),(25,true),(34,false),(71,true),(3,false)],[3177,631,581,738]⟩))
          (.leaf (⟨[(34,false),(12,true),(14,false),(71,true),(3,false),(53,true)],[3177,3252,3251,3221,3245,152,214,1279,1219,924,1164,1176,286,893,313,1285,1010,3253,330,1026,123]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(14,false),(71,true),(3,false),(53,true)],[3177,3251,3221,3245,152,3252,3254,385,725,104,286,116,607,183,553,381,998]⟩))
          (.leaf (⟨[(14,false),(71,true),(3,false),(53,true)],[3177,3221,3245,3251,3255,14,607,30,278,208,1495,605,184]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(13,true),(71,true),(3,false),(53,true)],[3177,3221,3256,2808,1283,1335,1115,109,2724,716,1003]⟩))
          (.leaf (⟨[(62,true),(7,true),(4,false),(13,true),(14,true),(5,false),(71,true),(53,true)],[3177,607,1323,629,480]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(12,true),(13,true),(71,true),(3,false),(53,true)],[3177,3257,3221,3256,2808,1283,1335,660,1279,1171,968,720,1007,613,884,3258,694,1938]⟩))
          (.leaf (⟨[(12,true),(13,true),(71,true),(3,false),(53,true)],[3177,3256,1335,3221,1283,3259,43,281,426,716,551]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(16,true),(4,false),(43,false),(14,true),(5,false),(71,true),(53,true)],[1115,1111,492]⟩))
          (.leaf (⟨[(62,true),(8,true),(52,false),(7,false),(23,true),(4,false),(13,true),(14,true),(53,true)],[3177,1323,581,808]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(13,true),(71,true),(3,false),(53,true)],[3177,3260,3256,1335,3221,174,3261,14,6,607,1123,993,30,38,652,1415,3262,954,758,1515]⟩))
          (.fork 1
            (.leaf (⟨[(62,true),(44,false),(52,true),(34,true),(8,false),(13,true),(14,true),(3,false),(53,true)],[1323,1573,692]⟩))
            (.leaf (⟨[(16,false),(13,true),(71,true),(3,false),(53,true)],[3177,3256,3263,43,3221,3260,14,1115,426,281,210,928,1339,1289,3264,592,242,57]⟩))))))

private def steps099 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(52,false),(11,true),(23,false),(43,false),(13,true),(14,true),(53,true)],[1323,1091,1470]⟩))
          (.leaf (⟨[(13,true),(71,true),(3,false),(53,true)],[3177,3256,3221,1335,3260,3263,43,281,14,1115,426,3265,1295,438,1119,79,3266,592,242,57]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(4,false),(12,true),(71,true),(3,false),(53,true)],[3267,3256,1283,178,3221,1115,1111,2623]⟩))
          (.leaf (⟨[(4,false),(12,true),(71,true),(3,false),(53,true)],[3177,3256,1283,3267,3221,178,1279,660,1343,672,1287,3268,44,607,1123,68,80,3253,1030,694,449]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(71,true),(3,false),(53,true)],[3177,3269,3256,1283,3267,3221,1115,1,426,607,1111,176]⟩))
          (.leaf (⟨[(62,true),(43,true),(52,false),(4,true),(12,true),(14,true),(5,false),(71,true),(53,true)],[1283,1259,843,742]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(23,true),(11,false),(4,true),(12,true),(13,false),(14,true),(5,false),(71,true),(53,true)],[3177,499,607,1283,888,869,1418,564,1287,397,113,1064,3271,1030,1462,449]⟩))
          (.leaf (⟨[(43,false),(25,true),(44,false),(7,false),(23,true),(11,false),(34,false),(13,false),(71,true),(3,false)],[3177,716,720,605,3253,1030,1560,449]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(12,true),(71,true),(3,false),(53,true)],[3177,3270,3269,3256,1283,3267,3221,607,499,3272,3273,487,3271,1030,1515,515,738]⟩))
          (.leaf (⟨[(43,false),(44,false),(25,true),(23,false),(11,false),(34,false),(13,false),(3,false),(53,true)],[3177,716,990,609]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(71,true),(3,false),(53,true)],[3177,3267,3256,3221,1283,3269,3270,3274,426,551,3275,555,438,1287,3271,1030,594,515]⟩))
          (.leaf (⟨[(11,true),(4,false),(71,true),(3,false),(53,true)],[3177,3267,3276,3221,156,3256,1115,109,184,192,1001,1291,390,174,1551]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(71,true),(3,false),(53,true)],[3177,3276,3267,3221,3277,14,6,607,1487,172]⟩))
          (.leaf (⟨[(62,true),(52,false),(43,false),(31,true),(32,true),(23,false),(11,true),(14,true),(53,true)],[1091,1531,1470]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(71,true),(3,false),(53,true)],[3177,3278,3276,3267,3256,3221,1115,109,184,1001,499,75,894,870,364,1551,1545,172,1064,727,3279,242,1202,529]⟩))
          (.fork 1
            (.leaf (⟨[(71,true),(3,false),(53,true)],[3177,3221,3256,3267,3276,3278,3280,14,607,499,30,172,184,1121,555,487,1487,904,210,385,3253,242,1026,123]⟩))
            (.leaf (⟨[(5,true),(32,true),(4,false),(12,true),(3,false),(53,true)],[3177,3281,2438,2108,1255,166,9,761,2547,80,718,1054,1453]⟩))))))

private def steps100 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(4,false),(12,true),(3,false),(53,true)],[3281,2438,2108,154,1255,3282,152,268,1531]⟩))
          (.leaf (⟨[(8,false),(32,false),(15,true),(4,false),(3,false),(53,true)],[3281,2438,2108,308,772,1365]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(12,true),(3,false),(53,true)],[3177,3281,2438,2108,3283,1259,166,1255,3284,109,337,2547,56,718,1054,951]⟩))
          (.leaf (⟨[(5,true),(14,false),(12,true),(3,false),(53,true)],[3177,3285,3281,2438,2108,587,819,984,499,583,1338,696,846,487,935,613,1058]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(12,true),(3,false),(53,true)],[3177,3285,3281,2438,3286,152,1,2547,1054,1338,286,609]⟩))
          (.leaf (⟨[(5,true),(12,true),(3,false),(53,true)],[3177,3281,2108,3287,1259,3285,2438,587,159,876,111,109,188]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(3,false),(53,true)],[3177,3288,3281,2108,3287,1259,3285,109,1,1091,2612,456,712,499,531,1095,487,1576]⟩))
          (.leaf (⟨[(8,true),(12,true),(3,false),(53,true)],[3177,3281,3289,2547,2438,1054,3288,2108,3287,1259,609,782,461,1263,1826,740,639]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(3,false),(53,true)],[3177,3281,2438,2108,3285,3287,1259,3288,3289,2547,1054,3290,692,531,1058,456,1581,511,509,782,800,316,1295]⟩))
          (.leaf (⟨[(17,false),(5,true),(32,true),(4,false),(3,false),(53,true)],[3291,3281,2438,2108,254,190,186,791,839,763,1228,678,1531]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(32,true),(4,false),(3,false),(53,true)],[3177,3281,2438,3292,111,2547,1054,718,421]⟩))
          (.leaf (⟨[(4,false),(14,false),(3,false),(53,true)],[3177,3291,3281,2438,2108,154,3293,152,1531,160,162,583,44,984,131,129,254,340,121]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(14,false),(3,false),(53,true)],[3177,3294,3291,3281,2438,2108,587,819,984,160,583]⟩))
          (.leaf (⟨[(8,true),(11,true),(31,true),(5,false),(4,true),(14,false),(62,true),(3,false)],[3177,129,701,202]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(14,false),(3,false),(53,true)],[3177,3281,2438,3295,152,3294,3291,2108,3296,228,286,397,75,527,960,1100,1533]⟩))
          (.fork 1
            (.leaf (⟨[(14,false),(3,false),(53,true)],[3177,3291,3281,2438,3294,3295,152,3297,2547,1054,1222,385]⟩))
            (.leaf (⟨[(11,true),(32,false),(5,true),(3,false),(53,true)],[3177,3298,3291,3281,111,254,1276,97]⟩))))))

private def steps101 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(4,false),(3,false),(53,true)],[3177,3298,3291,3281,2108,587,3293,3299,2547,22,186,331]⟩))
          (.leaf (⟨[(11,true),(4,false),(3,false),(53,true)],[3177,3281,2438,3291,3300,156,3298,2108,109,308,184,1343,172,712,97,101,3279]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(3,false),(53,true)],[3177,3298,3291,3281,2438,3300,3301,2547,14,184,186,113]⟩))
          (.leaf (⟨[(5,true),(3,false),(53,true)],[3177,3302,3298,3291,3281,2438,2108,587,819,160,331,254,1040,503,623,1060]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(3,false),(53,true)],[3177,3302,3298,3291,3281,2438,2108,109,252,184,63,2520,499,172,712,870,97,3279]⟩))
          (.leaf (⟨[(3,false),(53,true)],[3281,2438,3291,3302,3303,3304,2547,14,1054,1222,184,501,1451,898]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(16,false),(52,true),(44,true),(31,false),(22,false),(32,false),(13,true),(5,true),(53,true)],[3177,587,2203]⟩))
          (.leaf (⟨[(13,true),(5,true),(71,true),(14,false),(12,true),(4,false),(53,true)],[3177,3305,223,611,779,3066,5,924,15,3,1380,1010,1378,1059,211,3306,1462,534,17]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(43,true),(32,false),(13,false),(25,false),(5,true),(14,false),(53,true)],[3177,3305,755,587,1152,1428,1581]⟩))
          (.leaf (⟨[(11,true),(13,false),(25,false),(34,false),(5,true),(14,false),(12,true),(4,false),(53,true)],[3177,3305,223,9,15,1164,3308,298,1096,23]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(71,true),(14,false),(12,true),(4,false),(53,true)],[3177,3305,779,611,223,3307,3309,964,924,68,787]⟩))
          (.leaf (⟨[(44,false),(62,true),(11,true),(71,true),(14,false),(12,true),(4,false),(53,true)],[3177,3310,3305,284,255,131,37,562,504,538,29,2968]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(13,true),(71,true),(14,false),(12,true),(4,false),(53,true)],[3177,3305,3310,5,46,3,3311,1055,1003,1223,1199,1031,490,1396,1424,1583]⟩))
          (.leaf (⟨[(44,false),(62,false),(31,false),(11,true),(5,false),(14,false),(12,true),(4,false),(53,true)],[3177,3305,284,822,37,1257,1089,1408]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(71,true),(14,false),(12,true),(4,false),(53,true)],[3177,3310,3305,5,46,3,3312,3313,185,700,328,19]⟩))
          (.fork 1
            (.leaf (⟨[(23,true),(44,true),(62,true),(13,false),(5,false),(71,true),(14,false),(4,false),(53,true)],[3177,607,583,278,272,264,1583]⟩))
            (.leaf (⟨[(24,true),(43,true),(44,true),(62,true),(11,true),(13,false),(71,true),(14,false),(12,true),(4,false),(3,true)],[3177,629,23,272,264,1583]⟩))))))

private def steps102 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(43,true),(62,true),(11,true),(71,true),(14,false),(12,true),(4,false),(53,true)],[3310,3314,3311,3315,3305,3316,984,1581,1579,274,272,715,646,1301]⟩))
          (.leaf (⟨[(62,true),(11,true),(71,true),(14,false),(12,true),(4,false),(53,true)],[3314,3310,3305,3311,3315,3317,278,492,31]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(11,true),(71,true),(14,false),(12,true),(4,false),(53,true)],[3318,3314,3310,3305,286,284,3313,253,1217,276]⟩))
          (.leaf (⟨[(23,true),(44,true),(62,false),(11,true),(13,false),(5,false),(71,true),(14,false),(4,false),(53,true)],[3177,3305,607,1111,278,272,1495,419,1109,1493,1140,1310,19]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(23,false),(62,false),(11,true),(5,false),(14,false),(12,true),(3,true)],[330,1096,23]⟩))
          (.leaf (⟨[(25,false),(26,false),(17,true),(23,false),(44,true),(62,false),(11,true),(13,false),(71,true),(14,false),(12,true),(4,false)],[3177,996,1221,1049,1462,534,17]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(71,true),(14,false),(12,true),(4,false),(53,true)],[3177,3314,3310,3305,3318,3319,3320,3321,255,37,272,3322,1113]⟩))
          (.leaf (⟨[(71,true),(14,false),(53,true),(12,true),(4,false)],[3177,3310,3314,3323,44,46,607,1487,278]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(7,true),(17,false),(5,true),(71,false),(14,false),(12,true)],[3177,9,25,1288]⟩))
          (.leaf (⟨[(5,true),(14,false),(12,true),(4,false),(53,true)],[3177,3324,2438,2108,3305,223,755,587,310,3325,2547,952,1338,781]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(11,true),(14,false),(12,true),(4,false),(53,true)],[3177,3326,3324,2438,2108,3305,1338,286,284,1113,39,129,562,266,863]⟩))
          (.leaf (⟨[(17,false),(22,false),(11,true),(5,false),(71,false),(14,false),(12,true),(3,true)],[2438,342,1060,31]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(14,false),(12,true),(4,false),(53,true)],[3177,3326,3324,2438,2108,3305,3327,2520,3328,131,37,35,270,558,1029,1197,31,1458]⟩))
          (.leaf (⟨[(14,false),(12,true),(53,true),(4,false)],[3177,3324,2438,3326,3329,2547,1338,286,1054,609]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(32,false),(5,true),(34,false),(71,true),(23,false),(14,true),(53,true)],[3177,41,1335,1380]⟩))
          (.fork 1
            (.leaf (⟨[(52,true),(44,false),(11,true),(25,false),(71,true),(14,true),(4,false)],[3177,97,1119,562]⟩))
            (.leaf (⟨[(6,true),(32,false),(11,true),(25,false),(34,false),(14,true),(12,true),(3,true)],[23,197,1430]⟩))))))

private def steps103 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(5,true),(71,true),(12,true),(4,false),(53,true)],[3177,3305,223,611,3330,1283,221,13,9,3331,3333,298,306,1259,3186,1581,682]⟩))
          (.leaf (⟨[(5,true),(71,true),(12,true),(4,false),(53,true)],[3177,3330,1283,3305,221,13,611,223,3334,82,964,150,497,41,783,775,80,3186,920,296,1030,1139]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(11,true),(71,true),(12,true),(4,false),(53,true)],[3177,3305,3330,1283,1115,11,3333,3335,13,492,1259,742,1424,1583,3332]⟩))
          (.leaf (⟨[(11,true),(71,true),(12,true),(4,false),(53,true)],[3177,3335,3330,1283,3305,221,13,1115,11,492,3333,1335,3336,760,296,762,1271]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(71,true),(12,true),(4,false),(53,true)],[3177,3305,3330,221,13,3335,3337,44,118,1335,5,255,37,566]⟩))
          (.leaf (⟨[(12,true),(4,false),(53,true)],[3177,3305,3330,13,221,3338,2108,2438,308,1259,29,616,215,587,211,1426]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(71,true),(14,false),(4,false),(53,true)],[3177,3339,3305,779,611,930,607,431,180,730,1003,497,924,70,435,3193,1462,954,415]⟩))
          (.leaf (⟨[(13,false),(71,true),(14,false),(4,false),(53,true)],[3339,3340,158,3305,156,775,1543,278]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(22,true),(11,false),(31,true),(5,false),(71,true),(14,false),(53,true)],[3177,3305,104,775,381,924]⟩))
          (.leaf (⟨[(71,true),(14,false),(4,false),(53,true)],[3177,3339,3305,3340,158,3341,3,46,3342,463,387,389,228,216,777,401,3107,942,954,92,583]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(14,false),(4,false),(53,true)],[3177,3343,2438,2108,3339,3305,755,587,168,918,583]⟩))
          (.leaf (⟨[(14,false),(4,false),(53,true)],[3339,3305,3343,2108,2438,3344,158,156,751,1531,270]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(71,true),(5,true),(4,false),(53,true)],[3177,611,3345,3339,3305,1335,153,890,111,109,194]⟩))
          (.leaf (⟨[(71,true),(5,true),(4,false),(53,true)],[3177,3345,3339,3305,779,611,3346,180,894,343,607,547,972,1220,615,567,922,2916,1426,950,203]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(4,false),(53,true)],[3177,3345,3339,3305,3347,2108,2438,755,587,168,751,583,331,1276,916,310,325]⟩))
          (.fork 1
            (.leaf (⟨[(11,true),(13,true),(71,true),(4,false),(53,true)],[3177,3345,1335,3348,3305,1115,11,3,492,662,607]⟩))
            (.leaf (⟨[(62,true),(7,false),(25,false),(43,false),(13,true),(4,false),(53,true)],[3177,3348,492,3345,1323,583,812,512,518,983]⟩))))))

private def steps104 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(13,true),(71,true),(4,false),(53,true)],[3177,3349,3345,1335,3348,3339,3305,492,607,431,3350,954,985,1562,1506,467]⟩))
          (.leaf (⟨[(62,true),(13,true),(71,true),(4,false),(53,true)],[3351,3349,3345,1335,3348,1323,3258,812,1357,1509,106]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(71,true),(4,false),(53,true)],[3177,3348,3345,3339,3305,1335,3349,3351,463,3352,954,1515,822,1339,3107,1574]⟩))
          (.leaf (⟨[(71,true),(4,false),(53,true)],[3177,3348,3345,3339,3305,3353,156,11,775,435,44,80,180,68,431,1121,777,906,900,1487,3107,954,1040,1553]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(53,true)],[3177,3305,3339,3345,3348,3354,2438,156,11,435,2547,80,970,834,777]⟩))
          (.leaf (⟨[(12,true),(13,true),(71,true),(5,true),(14,false),(53,true)],[3177,3355,831,611,3305,779,3066,5,924,1380,15]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(71,true),(5,true),(14,false),(53,true)],[3177,3355,831,611,3305,779,283,3356,930,1220,499]⟩))
          (.leaf (⟨[(71,true),(5,true),(14,false),(53,true)],[3177,3355,3305,779,611,831,3357,996,1164,499,363,435,1420]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(14,false),(53,true)],[3177,3355,3305,3358,2108,2438,755,587,819,984,1152,499,431,367,1406]⟩))
          (.leaf (⟨[(62,true),(17,true),(16,false),(7,false),(23,true),(11,true),(14,false),(53,true)],[3177,583,1085,326]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(16,false),(7,false),(23,true),(11,true),(12,true),(13,true),(14,false),(53,true)],[3177,3305,431,3355,499,1,5,1068,79,3360,1402,636,23]⟩))
          (.leaf (⟨[(62,true),(25,true),(16,false),(23,true),(71,true),(14,false),(53,true)],[3177,607,583,1509,326]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(11,true),(12,true),(13,true),(71,true),(14,false),(53,true)],[3177,3355,1,3305,5,3359,607,431,1111,3361,3362,1402,1515,55,320]⟩))
          (.leaf (⟨[(7,true),(62,true),(12,true),(13,true),(71,true),(53,true)],[3177,3305,5,3355,173,181,629,797,1394]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(25,false),(23,false),(12,true),(13,true),(71,true),(5,false),(53,true)],[3177,3305,5,3355,3364,494,843,578,518,1579]⟩))
          (.fork 1
            (.leaf (⟨[(62,false),(23,false),(11,true),(12,true),(13,true),(14,false),(53,true)],[3177,3355,1,3305,5,3359,3321,187,191,1478,1402,1089]⟩))
            (.leaf (⟨[(11,true),(12,true),(13,true),(71,true),(14,false),(53,true)],[3177,3305,5,3359,3363,3366,3365,29,1055,1135,631,1010,322,1113]⟩))))))

private def steps105 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(12,true),(13,true),(71,true),(14,false),(53,true)],[3177,3367,3305,5,3359,3355,607,499,431,104,29,3362,1026,167,21,1406]⟩))
          (.leaf (⟨[(7,true),(23,false),(12,true),(13,true),(71,true),(53,true)],[3177,3305,5,3355,173,181,775,1380]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(13,true),(71,true),(14,false),(53,true)],[3177,3359,3305,3367,3368,3369,104,106,29]⟩))
          (.leaf (⟨[(23,true),(11,true),(13,true),(71,true),(14,false),(53,true)],[3177,3305,3,3370,3359,3355,431,1111,228,3235,3362,501,1262,1402,1515]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(11,true),(13,true),(71,true),(14,false),(53,true)],[3177,3305,3,3370,3371,868,3359,3355,930,467,179,719,383,942,928,1492,191,773,3238,1565,699,1468]⟩))
          (.leaf (⟨[(11,true),(13,true),(71,true),(14,false),(53,true)],[3177,3370,3359,3355,3305,3,3371,868,3372,463,557,228]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(13,true),(71,true),(14,false),(53,true)],[3177,3373,3370,3359,3355,3305,607,499,431,216,104,898,391]⟩))
          (.leaf (⟨[(25,false),(13,true),(71,true),(14,false),(53,true)],[3177,3374,3373,3370,3359,3355,3305,104,930,775,311,467,940]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(71,true),(14,false),(53,true)],[3177,3359,3355,3305,3370,3373,3374,3375,463,67,551,228,898,1224,2373,829]⟩))
          (.leaf (⟨[(23,true),(11,true),(12,true),(71,true),(14,false),(53,true)],[3177,3355,3305,7,1,3376,3359,607,499,431,1111,278,1234,555,1066,3362,2963,1402]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(11,true),(12,true),(71,true),(14,false),(53,true)],[3377,3355,3305,7,3376,3359,994,996,655,723,1388,187,3321,843,1581,270]⟩))
          (.leaf (⟨[(11,true),(12,true),(71,true),(14,false),(53,true)],[3177,3376,3359,3355,3305,3377,3378,31,551,278,1008,555]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(11,false),(71,true),(14,false),(53,true)],[3177,3376,3359,3355,3305,607,499,431,278,104,1176,555,1383,900]⟩))
          (.leaf (⟨[(25,false),(12,true),(71,true),(14,false),(53,true)],[3379,3380,3376,3359,3355,3305,104,996,255,775,723,932]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(71,true),(14,false),(53,true)],[3177,3376,3359,3355,3305,3379,3380,3381,463,29,551,106,1176,775]⟩))
          (.fork 1
            (.leaf (⟨[(23,true),(71,true),(14,false),(53,true)],[3177,3382,3376,3359,3305,607,431,216,278,467,383,906]⟩))
            (.leaf (⟨[(25,false),(71,true),(14,false),(53,true)],[3177,3383,3382,3376,3355,3305,930,996,467,723,942]⟩))))))

private def steps106 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(71,true),(14,false),(53,true)],[3177,3355,3305,3376,3382,3383,3384,463,551,942,1176,435]⟩))
          (.leaf (⟨[(23,true),(14,false),(53,true)],[3177,3385,2438,3359,3355,3305,499,431,1338,286,1176,487,609,363,435,1422]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(14,false),(53,true)],[3386,3385,2438,3359,3355,3155,616,996,829]⟩))
          (.leaf (⟨[(12,true),(14,false),(53,true)],[3177,3387,3386,3385,3359,3305,29,340,1122,609,39,37,1108]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(14,false),(53,true)],[3177,3388,3387,3385,3359,228,1286,609]⟩))
          (.leaf (⟨[(14,false),(53,true)],[3177,3355,3305,3385,2108,2438,3386,3389,451,699,984]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(31,true),(13,true),(71,true),(53,true)],[3177,3305,3,3355,3390,43,153,281,118,311,106,1335,1323,1357,812]⟩))
          (.leaf (⟨[(31,true),(13,true),(71,true),(53,true)],[3177,3355,3390,281,43,1335,3305,153,1175,3,118,311,79,494,5,3391,954,958,379]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(71,true),(53,true)],[3177,3390,3355,3305,1335,43,281,155,3392,1382,611,551,674]⟩))
          (.leaf (⟨[(5,true),(25,false),(23,true),(71,true),(53,true)],[3177,3305,431,3355,499,3390,13,779,831,1418,47,365,890]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(23,true),(71,true),(53,true)],[3177,3355,499,607,3393,3390,109,1111,316]⟩))
          (.leaf (⟨[(62,true),(17,true),(52,true),(16,true),(25,false),(43,false),(23,true),(13,false),(53,true)],[3390,1097,1365,1018]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(23,true),(71,true),(53,true)],[3177,3355,499,3390,3305,13,431,3395,898,1487,501,367,607,3393,3394,218,926,2552,230,3396,954,958,379]⟩))
          (.leaf (⟨[(23,true),(71,true),(53,true)],[3177,3393,3390,3355,3305,607,13,499,431,3395,898,501,1487,3397,318,1121]⟩)))
        (.fork 1
          (.leaf (⟨[(31,false),(5,true),(25,false),(71,true),(53,true)],[3177,3355,831,3305,779,3398,3393,3390,1382,888,11]⟩))
          (.fork 1
            (.leaf (⟨[(62,true),(52,true),(16,true),(35,false),(44,false),(5,true),(13,false),(53,true)],[3305,755,1365,1210]⟩))
            (.leaf (⟨[(5,true),(25,false),(71,true),(53,true)],[3398,3393,3390,3355,3305,779,831,3399,665,159,671,1418,1234,47,503,990,3400,954,958,379]⟩))))))

private def steps107 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(25,false),(71,true),(53,true)],[3177,3390,1283,3401,3398,3355,3305,1,11,7,3333,1382,1376,482,555,1581,594]⟩))
          (.leaf (⟨[(62,true),(35,false),(16,true),(52,true),(44,false),(12,true),(13,false),(53,true)],[3390,1259,1365,1210]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(25,false),(71,true),(53,true)],[3177,3401,3398,3393,3390,3355,3305,1283,221,3402,888,118,1169,37,1217,506,836,1056,1287,1277,3403,1030,1432,379]⟩))
          (.leaf (⟨[(62,true),(52,true),(16,true),(11,true),(25,false),(13,false),(53,true)],[3177,3355,63,3390,1091,1365,1018]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(25,false),(71,true),(53,true)],[3177,3404,3401,3398,3393,3390,3355,3305,109,11,870,928,230,1001,63,35,836,3405,1202,1198,371]⟩))
          (.leaf (⟨[(15,false),(31,true),(43,false),(11,false),(25,false),(13,false),(3,true)],[3177,1018,1014,375]⟩)))
        (.fork 1
          (.leaf (⟨[(35,false),(62,false),(31,true),(11,false),(12,false),(13,false),(3,true)],[3177,954,1202,375]⟩))
          (.leaf (⟨[(43,false),(25,false),(71,true),(53,true)],[3177,3406,3404,3398,3393,3390,3355,3305,990,890,3407,1359,3408,1271,397,958]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(71,true),(53,true)],[3177,3393,3390,3355,3305,3404,3406,3409,555,723,906,900,974,3408,1543,1357,1499,914]⟩))
          (.leaf (⟨[(12,true),(71,true),(53,true)],[3177,3355,3410,551,3305,463,3393,3390,1283,29,1234]⟩)))
        (.fork 1
          (.leaf (⟨[(71,true),(53,true)],[3177,3390,3355,3305,3393,3398,3410,463,611,1115,551,3411,898,391,557,922,1234,118,423,1125,866,3408,631,1365,136]⟩))
          (.leaf (⟨[(12,true),(25,false),(53,true)],[3177,3412,2108,3390,3355,3305,13,221,1259,616,587,819,159,1458,632,1374,763]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(25,false),(53,true)],[3177,3413,3412,2438,2108,3390,3355,3305,499,583,1222,1054,27,109,1087,352]⟩))
          (.leaf (⟨[(11,true),(25,false),(53,true)],[3177,3414,3413,3412,2438,3390,3355,3305,109,11,616,870,47]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(53,true)],[3412,2438,3415,2547,1054]⟩))
          (.fork 1
            (.leaf (⟨[(11,true),(12,true),(53,true)],[3177,3416,3305,29,3412,2438,2108,3390,3355,1,11,7,1091,1230,1368,1263]⟩))
            (.leaf (⟨[(12,true),(53,true)],[3177,3416,3412,2438,2108,3390,3305,13,221,29,1259,3417,2547,316,1050,209,389,1108,708,243]⟩))))))

private def steps108 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(11,true),(53,true)],[3177,3390,109,3418,3412,2108,3305,431,583,1087,248]⟩))
          (.leaf (⟨[(22,true),(53,true)],[3418,3416,3412,2438,3355,3305,2520,391,1222]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(53,true)],[3177,3420,3418,3412,2438,3390,3305,11,3419,870]⟩))
          (.leaf (⟨[(53,true)],[3390,3412,2438,3418,3420,3421,2547,898,1222,1050,1295]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(22,true),(4,false),(23,true),(11,true),(13,true),(12,true),(71,true),(3,false)],[3177,3422,871,666,1223,73,1491,776]⟩))
          (.leaf (⟨[(4,false),(23,true),(25,false),(11,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3422,3423,390,1223,2728,666]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(25,false),(3,false),(11,true),(13,true),(12,true),(14,false),(71,true)],[3177,3422,3424,45,1,664,1223,73,75,776,468,226,224,487,1491,2980,388,1394,376,745]⟩))
          (.leaf (⟨[(4,false),(25,false),(11,true),(12,true),(71,true),(3,false),(23,false)],[3177,3422,2623,9,2682,424,666,547]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(31,false),(23,false),(25,false),(11,true),(13,true),(3,false)],[3177,424,1382,61]⟩))
          (.leaf (⟨[(25,false),(11,true),(3,false),(71,true),(13,true),(12,true),(14,false)],[3422,3177,3425,3426,1,3427,157,2724,664,899,364]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(23,true),(11,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3422,3177,3428,1055,967,3423,402,666,971,9,929,214]⟩))
          (.leaf (⟨[(23,true),(11,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3428,1055,3429,45,1,664]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,true),(25,true),(11,true),(12,true),(14,false),(71,true),(3,false)],[3422,3177,967,9,927,226,780,143]⟩))
          (.leaf (⟨[(11,true),(13,true),(3,false),(71,true),(14,false),(12,true)],[3177,3422,3428,967,1055,3430,3431,666,1388,1,67,895,1061,1236]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(4,false),(25,false),(13,true),(12,true),(14,false),(71,true),(3,false)],[3422,3432,666,924,1223]⟩))
          (.fork 1
            (.leaf (⟨[(4,false),(25,false),(23,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3422,3432,3433,871,1000,390,1223]⟩))
            (.leaf (⟨[(62,true),(17,true),(16,true),(32,false),(4,true),(13,true),(12,true),(71,true)],[3422,309,299,1301,768]⟩))))))

private def steps109 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(25,false),(23,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3422,3434,3432,924,1223,181,1000,104,212,275,780,1112,1227,3435,750,1580,483]⟩))
          (.leaf (⟨[(25,false),(23,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3432,3434,3436,157,363,104,664,181,311,214,226,309,1227,468,2986,1090,1396,1199]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(8,false),(44,true),(25,true),(23,true),(13,true),(12,true),(71,true),(3,false)],[3422,1509,1199,752]⟩))
          (.leaf (⟨[(8,false),(44,true),(32,false),(23,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3422,1223,3437,3432,776,792,3438,750,1090,577]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(32,false),(4,false),(23,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3422,3177,3437,666,1223,3439,617,549,660]⟩))
          (.leaf (⟨[(4,false),(23,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3437,3432,3440,929,871,1447,70,46,402,619]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3432,3437,3441,67,551,1000,871,895,1061,1296]⟩))
          (.leaf (⟨[(44,false),(4,false),(25,false),(13,true),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3433,3442,3432,1000,1494,1227,545,1159,1450,624,1112,65,1126,3191,694,1586]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(16,true),(31,false),(22,true),(34,false),(44,true),(13,true),(71,true)],[3177,547,523,1345,686]⟩))
          (.leaf (⟨[(4,false),(25,false),(13,true),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3442,3432,3433,3443,1223,426,390,1450,361,907,1126,3444,1086,1462,1211]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(4,true),(25,false),(23,false),(11,false),(13,true),(12,true),(14,false),(3,false)],[424,924,181]⟩))
          (.leaf (⟨[(4,true),(25,false),(3,false),(23,false),(11,false),(13,true),(12,true),(14,false)],[3446,157,426,104,181]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(13,true),(12,true),(14,false),(71,true),(3,false)],[3442,3432,3445,3447]⟩))
          (.leaf (⟨[(32,false),(4,false),(25,true),(23,false),(11,false),(13,true),(12,true),(71,true),(3,false)],[3422,3177,666,366,1223,920,893,3444,750,1086,53]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(43,false),(16,true),(34,false),(25,true),(13,true),(71,true),(3,false)],[3177,1345,631,678]⟩))
          (.fork 1
            (.leaf (⟨[(44,false),(4,false),(13,true),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3432,3442,3448,3449,1000,895,1061,284,361,1236,1544,65,1159,730,732,3450,1086,848,249]⟩))
            (.leaf (⟨[(62,true),(35,true),(31,false),(7,false),(22,true),(34,false),(44,true),(13,true),(12,true)],[3177,523,1203,686]⟩))))))

private def steps110 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,false),(31,false),(7,false),(17,false),(22,true),(34,false),(44,true),(23,false),(11,false),(13,true),(12,true),(14,false)],[3422,1294,3452,1086,1310,1211]⟩))
          (.leaf (⟨[(31,false),(22,true),(44,true),(13,true),(12,true),(14,false),(71,true),(3,false)],[3422,3177,547,3448,1061,1223,3442,3432,3453,3444,1086,1090,1023,53,1021,678]⟩)))
        (.fork 1
          (.leaf (⟨[(22,true),(4,false),(13,true),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3451,3432,3442,3448,3449,547,3454,1547,1415,780]⟩))
          (.leaf (⟨[(4,false),(13,true),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3448,3442,3432,3449,3451,1223,3455,46,500,675,549,1386,884,3450,433,1610,534]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(12,true),(3,false),(71,true),(14,false)],[3177,3422,3432,3448,3456,67,551,1342,1000,555,1227,895,968]⟩))
          (.leaf (⟨[(11,true),(4,false),(25,false),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3457,154,280,3426,141,2728,178]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(11,false),(4,false),(25,false),(13,false),(14,false),(71,true),(3,false)],[3422,3177,68,154,280,605,429,417,1112,994,1294,547,2662,405,357,694]⟩))
          (.leaf (⟨[(4,false),(25,false),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3457,3458,68,3459,1002,44,547,2682]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(25,false),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3460,3457,1,152,1174,9,33,1172,75,143,564,624,792,176,2742,750,336,1309]⟩))
          (.leaf (⟨[(16,false),(44,false),(23,true),(4,true),(13,false),(14,false)],[3422,3177,1336,1342,487]⟩)))
        (.fork 1
          (.leaf (⟨[(62,false),(5,true),(22,true),(32,false),(23,true),(13,false),(14,false),(3,false)],[3422,750,1322,483]⟩))
          (.leaf (⟨[(5,true),(44,false),(32,false),(23,true),(25,false),(12,true),(14,false),(71,true),(3,false)],[3422,3457,3460,3462,1176,3461,1000,924,3463,1309,1301,1330,912,481]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(32,false),(23,true),(25,false),(12,true),(14,false),(71,true),(3,false)],[3461,924,3460,3457,3464,152,286,725]⟩))
          (.leaf (⟨[(62,true),(43,false),(26,true),(16,false),(44,true),(11,false),(4,true)],[3177,527,531,1012]⟩)))
        (.fork 1
          (.leaf (⟨[(16,false),(44,true),(32,false),(23,true),(11,false),(4,true),(25,false),(14,false),(71,true),(3,false)],[3177,3422,1126,212,555,559,988,3466,750,1090,577]⟩))
          (.fork 1
            (.leaf (⟨[(32,false),(23,true),(25,false),(12,true),(14,false),(71,true),(3,false)],[3422,3177,3461,3460,3457,924,3465,3467,1219,152,1174,864,3463,835,527,1309,1078]⟩))
            (.leaf (⟨[(62,true),(16,true),(44,false),(34,true),(35,true),(32,true),(13,false),(71,true)],[3422,1309,1565,1324]⟩))))))

private def steps111 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(25,false),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3461,3460,3457,3468,363,152,1174,888,661,673,1342,3469,1090,1322,481]⟩))
          (.leaf (⟨[(25,false),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3457,3460,3461,3470,1002,996,555,1126,1219,1225,1174]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(32,true),(8,true),(4,false),(25,true),(13,false),(12,true),(71,true)],[3177,617,929,605,274]⟩))
          (.leaf (⟨[(62,true),(7,false),(22,true),(31,false),(34,false),(44,true),(25,true),(71,true)],[3177,523,1497,686]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3471,3457,280,154,3431,3472,1002,44,549,421,231,675,990,178,1004,190,795,3473,1086,1322,1023]⟩))
          (.leaf (⟨[(23,true),(12,true),(14,false),(71,true),(3,false)],[3177,3422,3471,3474,551,3457,3462,929,1176,967,1000,557,286,3463,1509,1301,752]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(14,false),(3,false),(71,true)],[3422,3177,3457,3471,3474,551,3475,1002,1,967,1174]⟩))
          (.leaf (⟨[(44,false),(13,true),(52,false),(4,false),(25,false),(8,true),(12,false),(3,false)],[3422,3177,186,1488,77]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(52,false),(4,false),(25,false),(14,false),(71,true),(3,false)],[3422,3177,3476,208,220,3477,73,547,6]⟩))
          (.leaf (⟨[(23,true),(4,false),(25,false),(14,false),(71,true),(3,false)],[3422,3177,3476,220,605,208,3478,154,3459,429,143,190]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(13,true),(34,true),(4,false),(14,false),(71,true),(3,false)],[3422,3476,1168,186,1229]⟩))
          (.leaf (⟨[(13,true),(4,false),(25,false),(14,false),(71,true),(3,false)],[3177,3422,3476,3479,930,220,3478,3480,73,14,934,789]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(25,false),(14,false),(71,true),(3,false)],[3177,3422,3476,220,3479,930,3481,154,785,282,44,143,2576,131,801,1258]⟩))
          (.leaf (⟨[(13,true),(23,true),(25,false),(14,false),(71,true),(3,false)],[3177,3422,3476,220,605,208,3482,309,311,210,1112,45]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(25,false),(14,false),(71,true),(3,false)],[3422,3177,3482,3476,220,605,208,3483,994,547,1168,1170,363]⟩))
          (.fork 1
            (.leaf (⟨[(25,false),(14,false),(71,true),(3,false)],[3422,3177,3476,220,3482,3484,930,725,1168,868,547,545,30,172,73]⟩))
            (.leaf (⟨[(23,true),(14,false),(71,true),(3,false)],[3422,3177,3485,3476,220,617,605,222,210,145]⟩))))))

private def steps112 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(13,true),(4,false),(14,false),(71,true),(3,false)],[3177,3422,3486,3485,3476,220,73,141,2904,186,1342,77,1065,2702,49,139,1482]⟩))
          (.leaf (⟨[(13,true),(4,false),(14,false),(71,true),(3,false)],[3177,3422,3486,3485,3476,220,3487,6,934,545,1061,461,393,174,186,3444,1086,1192,1023]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(52,true),(11,true),(32,true),(13,false),(4,false),(25,true),(71,true),(3,false)],[1567,1135,166]⟩))
          (.leaf (⟨[(11,true),(4,false),(14,false),(71,true),(3,false)],[3177,3422,3488,154,3485,3476,220,141,178,174,461,1284,3489,1258,1322,1527]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(14,false),(71,true),(3,false)],[3422,3177,3486,3485,3476,3488,154,3490,14,1002,6,421,547,180]⟩))
          (.leaf (⟨[(62,true),(13,true),(52,true),(32,true),(7,false),(16,false),(17,true),(4,true),(12,false),(71,true)],[299,1567,238]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(71,true),(3,false)],[3422,3177,3476,220,3485,3486,3491,551,557,1168,1000,1010,385,141,143,214,1294,212,208,397,1006,3492,1258,1474,649]⟩))
          (.leaf (⟨[(11,true),(23,true),(13,true),(4,false),(25,false),(12,true),(71,true),(3,false)],[3422,3423,390,1223,923,1488]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(23,true),(13,true),(4,false),(25,false),(12,true),(71,true),(3,false)],[3422,3177,3494,3493,666,871,390,1488,1289,605,82]⟩))
          (.leaf (⟨[(23,true),(13,true),(4,false),(25,false),(12,true),(71,true),(3,false)],[3422,3493,3495,1223,1009,390,1452,871]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(13,true),(4,false),(25,false),(12,true),(71,true),(3,false)],[3422,3496,3493,666,1494,1227,1165,1450]⟩))
          (.leaf (⟨[(13,true),(4,false),(25,false),(12,true),(71,true),(3,false)],[3177,3493,3496,3497,1223,426,390,41]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(52,false),(44,false),(23,true),(13,false),(4,false),(14,true)],[3422,3177,832,1336,101]⟩))
          (.leaf (⟨[(44,false),(23,true),(13,false),(4,false),(12,true),(71,true),(3,false)],[3422,3493,666,3499,1287,1277,190]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(11,true),(44,true),(13,false),(4,false),(25,false),(71,true),(3,false)],[390,178,1051]⟩))
          (.fork 1
            (.leaf (⟨[(62,true),(43,true),(34,true),(44,true),(13,false),(4,false),(12,true),(71,true),(3,false)],[1561,1303,166]⟩))
            (.leaf (⟨[(11,true),(23,true),(4,false),(25,false),(12,true),(71,true),(3,false)],[3177,3422,3498,3500,3493,3501,25,971,923,780,622,229,9,828,3502,750,1516,93]⟩))))))

private def steps113 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(4,false),(25,false),(12,true),(71,true),(3,false)],[3177,3422,3498,3493,3500,3503,68,101,547,178,217,490,282,605,1341,2804,532,1020,1303]⟩))
          (.leaf (⟨[(4,false),(25,false),(3,false),(12,true),(71,true)],[3422,3177,3498,3504,3426,68,1002,44,547,2682]⟩)))
        (.fork 1
          (.leaf (⟨[(43,true),(13,true),(25,false),(12,true),(71,true),(3,false)],[3177,3422,3505,3493,43,555,1227,1450,470,181]⟩))
          (.leaf (⟨[(13,true),(25,false),(12,true),(71,true),(3,false)],[3177,3422,3505,3493,43,3506,1494,1223,1339,426,776,287]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(44,false),(23,true),(25,false),(12,true),(71,true),(3,false)],[3177,3422,3507,3505,3493,1,664,47,9,1488,1172,1109]⟩))
          (.leaf (⟨[(34,false),(11,false),(44,false),(23,true),(13,false),(4,true),(25,false),(71,true)],[3422,3177,888,363,1550,1452,555]⟩)))
        (.fork 1
          (.leaf (⟨[(52,true),(44,false),(23,true),(25,false),(12,true),(71,true),(3,false)],[3422,3177,3505,3507,3508,3509,3493,1287,487,720,1052,101,489,217,2804,1476,1012,475]⟩))
          (.leaf (⟨[(62,true),(35,true),(16,true),(34,true),(44,false),(13,false),(14,true),(71,true)],[3422,1309,1357,1324]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(23,true),(25,false),(12,true),(71,true),(3,false)],[3422,3507,3505,3493,3508,3509,3510,1488,1336,1112,869,1123,999,1289,664,1422,3511,750,1530,483]⟩))
          (.leaf (⟨[(11,true),(23,true),(25,false),(12,true),(71,true),(3,false)],[3177,3422,3512,3507,3505,1,75,188,1172,605,9,1332,545,2735,405,843,754]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(23,true),(25,false),(12,true),(71,true),(3,false)],[3177,3422,3513,3512,3507,3505,3493,888,159,363,1219,1452,1296,555,943,195,3466,790,776,750,1460,577]⟩))
          (.leaf (⟨[(17,false),(16,false),(32,false),(22,false),(8,false),(52,true),(11,false),(44,true),(23,true),(4,true),(25,false),(3,false)],[3177,3422,487,150,1070,3466,750,1142,577]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(16,false),(32,false),(35,false),(52,true),(34,true),(11,false),(44,true),(23,true),(4,true),(25,false),(71,true),(3,false)],[3422,3177,1491,605,487,835,3493,3515,2804,1012,1020,475,1359,758]⟩))
          (.leaf (⟨[(16,true),(43,false),(35,false),(44,true),(23,true),(25,false),(12,true),(14,true),(71,true)],[1123,1219,1422]⟩)))
        (.fork 1
          (.leaf (⟨[(52,true),(23,true),(25,false),(12,true),(71,true),(3,false)],[3177,3514,3513,3512,3507,3505,3493,1287,487,3517,3516,363,1445,900]⟩))
          (.fork 1
            (.leaf (⟨[(23,true),(25,false),(12,true),(71,true),(3,false)],[3177,3422,3505,3493,3512,3513,3514,3518,1112,285,113,1011,1289,1221,620,1376,1123,3466,1630,754]⟩))
            (.leaf (⟨[(44,false),(23,false),(13,false),(4,true),(25,false),(71,true)],[3422,3177,1494,1002,555,63,1066]⟩))))))

private def steps114 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(23,false),(13,false),(4,true),(25,false),(71,true)],[3177,3422,3520,75,1004,1128,1051]⟩))
          (.leaf (⟨[(34,false),(11,false),(23,false),(13,false),(4,true),(25,false),(12,true),(14,true),(3,false)],[426,888,159]⟩)))
        (.fork 1
          (.leaf (⟨[(16,false),(52,true),(25,false),(12,true),(71,true),(3,false)],[3422,3177,3505,3493,1287,3519,3507,3520,835,438,555,3521,1128,106,3466,1277,547,750,1474,529]⟩))
          (.leaf (⟨[(52,true),(25,false),(12,true),(71,true),(3,false)],[3422,3177,3493,3505,3507,3519,3521,3522,3520,1287,835,438,555,3523,1219,866,1386,1289,547,188,2573,529,801,676]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(12,true),(71,true),(3,false)],[3422,3493,3505,3507,3519,3520,3521,3522,3524,990,1112,1221]⟩))
          (.leaf (⟨[(44,false),(23,true),(4,false),(12,true),(71,true),(3,false)],[3422,3177,3525,3493,931,1121,666,3500,929,871,256,1236,605,867,3253,694,1024,1153]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(23,true),(4,false),(12,true),(71,true),(3,false)],[3526,3493,3525,1121,967,1055,190]⟩))
          (.leaf (⟨[(13,true),(23,true),(4,false),(12,true),(71,true),(3,false)],[3422,3527,3526,3525,3493,997,1339,1009,654,1116,929]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(4,false),(12,true),(71,true),(3,false)],[3422,3177,3525,3493,1121,931,3528,282,178,103]⟩))
          (.leaf (⟨[(62,true),(26,true),(7,true),(5,false),(11,true),(23,false),(12,true),(71,true),(3,false)],[3177,959,629,414]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(44,false),(4,false),(12,true),(71,true),(3,false)],[3177,3422,666,3529,3525,3493,967,925,9,927,790,1448,664,143,865,190,3530,694,1474,1153]⟩))
          (.leaf (⟨[(62,true),(5,false),(7,true),(52,true),(32,true),(23,false),(71,true),(3,false)],[3177,1567,629,414]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(52,true),(34,false),(44,false),(4,false),(12,true),(71,true),(3,false)],[3422,3529,3531,1002,666,3525,3493,1287,995,1159,1277,730,500,402,1386,621,3532,1086,694,1783]⟩))
          (.leaf (⟨[(62,true),(26,true),(5,true),(44,false),(4,false),(25,true),(71,true)],[3177,3422,631,591,820]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(34,false),(44,false),(4,false),(12,true),(71,true),(3,false)],[3177,3422,3533,1544,776,3529,3531,1002,666,3525,3493,41,229,402,3534,1086,1474,1155]⟩))
          (.fork 1
            (.leaf (⟨[(62,true),(17,false),(22,true),(26,true),(7,true),(13,true),(23,false),(71,true)],[3177,3422,1039,629,1104]⟩))
            (.leaf (⟨[(22,true),(26,true),(31,true),(8,true),(7,true),(52,false),(11,false),(32,true),(44,false),(23,false),(25,true),(12,true),(14,true),(71,true)],[3177,3422,1002,2317,1061,545,3536,1086,1354,1155]⟩))))))

private def steps115 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(6,false),(5,false),(31,true),(44,false),(4,false),(12,true),(14,true)],[3422,820,826,1145]⟩))
          (.leaf (⟨[(34,false),(44,false),(4,false),(12,true),(71,true),(3,false)],[3177,3422,3531,666,3529,3525,3493,3533,832,776,1544,3535,504,3537,3538,631,1086,1474,1155]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(4,false),(12,true),(71,true),(3,false)],[3177,3422,3529,3525,3493,666,3531,1002,3539,421,1165,664,3538,838,631,237,1086]⟩))
          (.leaf (⟨[(11,true),(4,false),(12,true),(71,true),(3,false)],[3422,3177,3540,3529,3525,3493,967,1055,190,143,1053,780,927,1119,366,438,1051,178,2874,1434,412,523]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(34,false),(4,false),(12,true),(71,true),(3,false)],[3177,3422,3541,3540,3529,3525,3493,1339,3449,776,1177,287,780,658,547,3247,1086,1474,1155]⟩))
          (.leaf (⟨[(34,false),(4,false),(12,true),(71,true),(3,false)],[3177,3541,3529,3525,3493,3542,44,178,103]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(43,false),(22,true),(7,false),(34,true),(44,true),(12,true),(71,true)],[3177,1223,523,1303,292]⟩))
          (.leaf (⟨[(4,false),(12,true),(71,true),(3,false)],[3177,3422,3525,3493,3529,3540,3541,3543,1223,44,103,421,217,176,366,1413,1415,1116,190,1341,3544,750,1432,205]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,false),(34,false),(17,false),(44,false),(25,true),(14,true),(3,false)],[3422,3177,664,1236,103]⟩))
          (.leaf (⟨[(23,true),(12,true),(71,true),(3,false)],[3422,3177,3525,3545,551,3493,43,1121,931,3546,363,869,1550,555,487,776,3253,750,1038,89]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(71,true),(3,false)],[3177,3422,3547,3525,3545,551,3493,1,967,664,1386,47]⟩))
          (.leaf (⟨[(62,true),(26,true),(5,false),(4,true),(25,true),(71,true)],[3177,3422,551,631,531,826]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(12,true),(71,true),(3,false)],[3177,3422,3545,3525,3547,551,3548,1002,67,3493,920,157,664,106,273,776,1116,557,3549,1086,1474,1155]⟩))
          (.leaf (⟨[(62,true),(17,false),(26,true),(35,true),(5,true),(34,true),(11,false),(25,true)],[3177,3422,1461,591,1088]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(71,true),(3,false)],[3177,3422,3493,3525,3545,551,3547,3548,1002,67,3550,181,385,895,106,1386,157,1390,79,3551,750,1474,271]⟩))
          (.fork 1
            (.leaf (⟨[(44,false),(23,true),(4,false),(25,false),(71,true),(3,false)],[3422,3177,3552,3493,666,186,113,1289,184,468,776,115,2551,198,950,1513]⟩))
            (.leaf (⟨[(34,false),(23,true),(4,false),(25,false),(71,true),(3,false)],[3422,3553,3552,3493,390,1491,1011,1280]⟩))))))

private def steps116 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(43,true),(22,false),(13,true),(11,true),(34,true),(44,true),(4,false),(3,false)],[1031,1561,378]⟩))
          (.leaf (⟨[(13,true),(5,true),(11,true),(23,true),(4,false),(25,false),(71,true),(3,false)],[3177,3422,3554,3553,3493,1339,1009,41,1484,1165,3555,750,1516,93]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(31,true),(52,true),(13,false),(5,true),(34,true),(71,true),(3,false)],[3552,1553,855,160]⟩))
          (.leaf (⟨[(52,true),(5,true),(11,true),(23,true),(4,false),(25,false),(71,true),(3,false)],[3177,3422,3556,3554,3553,3552,3493,605,1491,1119,192,560,400,1549,3557,750,532,93]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(43,true),(8,false),(22,true),(34,true),(44,true),(23,true),(3,false)],[3422,1479,1561,752]⟩))
          (.leaf (⟨[(22,true),(5,true),(11,true),(23,true),(4,false),(25,false),(71,true),(3,false)],[3422,3558,3556,3554,3553,3552,3493,1011,507,194,1332,865,3559,750,1516,93]⟩)))
        (.fork 1
          (.leaf (⟨[(32,false),(62,true),(5,true),(11,true),(23,true),(4,false),(25,false),(71,true),(3,false)],[3177,3560,3558,3556,3554,3553,3552,1158,1376,1561,1553,166,1146,87]⟩))
          (.leaf (⟨[(62,true),(5,true),(11,true),(23,true),(4,false),(25,false),(71,true),(3,false)],[3177,3422,3556,3554,3553,3552,3561,417,785,1565,172,752,1561]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(11,true),(23,true),(4,false),(25,false),(71,true),(3,false)],[3177,3422,3554,3553,3552,3493,3556,3558,3560,3562,1516,93,91,168,534,164,1630]⟩))
          (.leaf (⟨[(11,true),(23,true),(4,false),(25,false),(71,true),(3,false)],[3422,3553,3552,3493,3563,222,1011,1109,490]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(4,false),(25,false),(71,true),(3,false)],[3177,3552,3553,3564,30,6,547]⟩))
          (.leaf (⟨[(44,false),(4,false),(25,false),(71,true),(3,false)],[3422,3565,3552,3493,666,186,1494,1289,426,390,343,1049,30]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(4,false),(25,false),(71,true),(3,false)],[3422,3177,3566,3565,3552,3493,2682,547,41,624,172,545]⟩))
          (.leaf (⟨[(4,false),(25,false),(71,true),(3,false)],[3422,3552,3493,3565,3566,3567,492,222,1341,490,14,1049]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(23,true),(25,false),(71,true),(3,false)],[3177,3422,3568,3493,43,3552,1170,184,363,113,605,429,664,1112,2892]⟩))
          (.fork 1
            (.leaf (⟨[(62,true),(16,false),(34,true),(43,true),(44,true),(4,true),(25,false),(12,false)],[3177,527,1561,948]⟩))
            (.leaf (⟨[(5,true),(44,true),(13,false),(4,true),(25,false),(12,false),(14,true),(71,true)],[3177,3422,285,835,1332,1112,1280,63,661,2957,1160,727,3570,1516,356,93]⟩))))))

private def steps117 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(25,false),(71,true),(3,false)],[3422,3177,3568,3552,3493,43,3569,3571,222,75,1011,30,894,101,731,417,210,3516]⟩))
          (.leaf (⟨[(11,true),(44,false),(23,false),(4,true),(25,false),(12,false),(14,true),(71,true)],[3177,3422,1494,555,3520,63,61,2957,1128,928,1233,1049,1488,3492,1474,1462,1153]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(25,false),(71,true),(3,false)],[3422,3572,3568,3552,3493,1494,3520,3573,14,30,279]⟩))
          (.leaf (⟨[(62,true),(43,false),(22,false),(52,false),(5,true),(44,true),(4,true)],[3177,527,823,1466]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(25,false),(71,true),(3,false)],[3177,3422,3574,3572,3568,3552,3493,75,3521,222,1128,1339,41,63,3575,1516,242,93]⟩))
          (.leaf (⟨[(25,false),(71,true),(3,false)],[3422,3552,3493,3568,3572,3574,3576,14,285,835,1112]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(4,false),(71,true),(3,false)],[3422,3177,3577,3552,3493,1121,222,186,103,617,174,256,194,997,1421,190,80,1415,2908,1036,378,1561]⟩))
          (.leaf (⟨[(11,true),(44,false),(4,false),(71,true),(3,false)],[3422,3177,3493,3552,186,666,1289,3578,3577,143,832,180,730,995,1119,1291,502,174,2833,2702,1482,49]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(4,false),(71,true),(3,false)],[3422,3578,3577,3552,186,3579,1002,6,1061]⟩))
          (.leaf (⟨[(5,true),(11,true),(4,false),(71,true),(3,false)],[3177,3577,3580,1055,3578,3552,3493,103,105,174,178,182,1053,421,1421,940]⟩)))
        (.fork 1
          (.leaf (⟨[(11,true),(4,false),(71,true),(3,false)],[3422,3177,3580,3577,3552,1055,3581,222,1053,143,172]⟩))
          (.leaf (⟨[(4,false),(71,true),(3,false)],[3422,3177,3577,3552,3493,3578,3580,3582,14,6,934,103,41,1419,178]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(71,true),(3,false)],[3177,3422,3577,3583,551,3552,3493,43,1121,184,222,617]⟩))
          (.leaf (⟨[(34,false),(17,false),(13,true),(5,true),(11,true),(71,true),(3,false)],[3177,3422,3493,3577,105,103,3584,3583,551,3552,262,1280,1296,81,2833,1482,960,1153]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(34,true),(35,true),(23,false),(25,true),(71,true)],[3177,3422,461,1461,631,600]⟩))
          (.fork 1
            (.leaf (⟨[(17,false),(13,true),(5,true),(11,true),(71,true),(3,false)],[3177,3422,3493,3583,47,3577,105,103,551,3584,258,3585,385,461,400,555,3586,1474,848,271]⟩))
            (.leaf (⟨[(42,true),(34,false),(13,true),(7,false),(5,true),(4,true),(12,false),(14,true)],[271,269,236]⟩))))))

private def steps118 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(34,false),(13,true),(7,false),(5,true),(11,true),(44,false),(23,false),(4,true),(12,false),(14,true)],[3422,3177,3588,1482,93,91,236]⟩))
          (.leaf (⟨[(13,true),(5,true),(11,true),(71,true),(3,false)],[3177,3422,3493,3583,47,3577,105,551,3584,3552,3587,3589,385,965,1386]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(11,true),(71,true),(3,false)],[3177,3422,3577,3583,551,3584,3552,3493,103,105,47,3590,1170,1336,172,1004,1289,2833,1234,1482,882,1557]⟩))
          (.leaf (⟨[(13,true),(52,true),(26,false),(16,false),(22,false),(17,true),(5,false),(11,true),(23,false),(4,true),(12,false),(71,true)],[3422,3177,143,218,3492,1474,594,49]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,true),(32,true),(52,true),(16,false),(43,true),(7,false),(4,true),(25,true),(12,false)],[515,1429,238]⟩))
          (.leaf (⟨[(11,true),(71,true),(3,false)],[3422,3177,3577,3583,551,3584,3552,3591,222,664,143,385,790,838,1415,1239,397,210,218,3592,3593,1482,1042,51]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(71,true),(3,false)],[3177,3422,3493,3577,3552,3584,3594,14,103,934,3583,551,1002,920,922,787,2833,3588,1482]⟩))
          (.leaf (⟨[(71,true),(3,false)],[3422,3177,3493,3552,3577,3583,3584,551,3594,14,1002,934,41,3595,3586,1086,1478,267]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(32,true),(34,true),(44,false),(4,false),(25,false),(71,false)],[3422,3177,2438,1054,2108,417,832,310,562,923,131,1433,168]⟩))
          (.leaf (⟨[(12,true),(43,true),(11,true),(44,false),(4,false),(3,false)],[3422,3177,666,3596,718,2438,2108,25,9,714,832,310,1157,1193,131,270]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(4,false),(25,false),(3,false)],[3177,3422,3596,2438,2108,718,1054,666,3597,1494,3598,186,131,160,820,1525]⟩))
          (.leaf (⟨[(4,false),(25,false),(3,false)],[3177,3596,2438,2108,3599,2520,2547,390,556,1060,129,131,166,807,1561,292]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(23,true),(11,true),(44,false),(4,true),(3,false)],[3422,3177,3596,1,664,9,1542,1546,487]⟩))
          (.leaf (⟨[(23,true),(11,true),(44,false),(4,true),(3,false)],[3177,3422,3596,2438,2108,3601,184,129,581,1324]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(25,false),(3,false)],[3177,3422,3600,3596,2438,2108,1054,3602,1494,63,1128,1066,131,531,160,1482,1350,696,963]⟩))
          (.fork 1
            (.leaf (⟨[(25,false),(3,false)],[3177,3596,2438,3600,3603,2520,2547,1060,75]⟩))
            (.leaf (⟨[(44,false),(4,false),(3,false)],[3422,3177,3604,3596,2438,2108,718,666,421,834,664,282,1377,2245,502,925,927,131,1519,196]⟩))))))

private def steps119 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(12,true),(4,false),(3,false)],[3422,3596,3605,2547,3604,2438,310,282,105,3325]⟩))
          (.leaf (⟨[(12,true),(4,false),(3,false)],[3422,3177,3596,3605,2547,3604,2438,3606,1053,722,830,1334,229,103,308]⟩)))
        (.fork 1
          (.leaf (⟨[(16,false),(4,false),(3,false)],[3177,3607,3605,3604,3596,2438,308,174,549]⟩))
          (.leaf (⟨[(17,false),(4,false),(3,false)],[3422,3608,3607,3596,3605,2547,2520,2438,254,222,1004,107]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(3,false)],[3422,3177,3604,3596,2438,3605,2547,3608,3609,1053,830,1334,103]⟩))
          (.leaf (⟨[(12,true),(44,false),(11,true),(3,false)],[3177,3422,3610,3602,3604,3596,2438,2108,1,664,714,105,1174,2778,955]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(11,true),(3,false)],[3177,3422,3610,3604,3596,2438,3611,1222,1170,385,925,1168]⟩))
          (.leaf (⟨[(12,true),(11,true),(3,false)],[3422,3177,3596,2438,3612,2520,3610,75,1004,3604,2108,1,1228,188,923,461,1587,581]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(3,false)],[3177,3422,3610,3604,3596,2438,3612,2520,75,3613,254,222,563,105,1006]⟩))
          (.leaf (⟨[(5,true),(17,false),(3,false)],[3422,3596,2438,3614,2547,1002,3610,3604,493,1048,1332,491]⟩)))
        (.fork 1
          (.leaf (⟨[(5,false),(3,false)],[3422,3177,3596,3614,2547,3610,3604,778,664,385]⟩))
          (.leaf (⟨[(3,false)],[3422,3177,3596,2438,3604,3610,3614,2547,1002,3616,493,3615,1334,1058,115]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(14,false),(22,false),(12,true),(44,false),(25,false),(4,false)],[3422,3617,1488,1068,284,211]⟩))
          (.leaf (⟨[(12,true),(44,false),(13,true),(11,true),(25,false),(4,false),(71,true)],[3422,3177,3617,5,1488,3332,3618,37,255,562]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(13,true),(11,true),(25,false),(4,false),(71,true)],[3617,3177,3422,3,3619,1168,11,3332,668,832,1488,1544,141,143,61,1128,2957,1685,581,805,820]⟩))
          (.fork 1
            (.leaf (⟨[(12,true),(13,true),(11,true),(25,false),(4,false),(71,true)],[3617,3422,3177,3,3620,73,668,11,5,1223,9,490,670,502,1549,2980,514,1398,49]⟩))
            (.leaf (⟨[(62,true),(34,false),(16,true),(17,true),(8,false),(13,true),(11,true),(25,false),(71,true)],[3617,3177,143,3,35,734,1049,1059,1345,2549]⟩))))))

private def steps120 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(11,true),(25,false),(4,false),(71,true)],[3177,3422,3617,3,3620,73,668,11,3621,194,158,35,143,734,624,182,991,2887,3622,1258,1516,415]⟩))
          (.leaf (⟨[(17,false),(12,true),(44,false),(11,true),(25,false),(4,false),(71,true)],[3617,3422,3177,3623,282,15,9,1494,1004,383,545,1452,280,3333,820,298,591]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(44,false),(71,true),(11,true),(25,false),(4,false)],[3617,3177,3624,37,255,562]⟩))
          (.leaf (⟨[(44,false),(11,true),(25,false),(4,false),(71,true)],[3617,3177,3422,3623,3625,1170,11,280,773,141,1336]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(12,true),(11,true),(25,false),(4,false),(71,true)],[3617,3422,3626,3623,282,15,1004,1128,1051]⟩))
          (.leaf (⟨[(62,false),(32,false),(23,false),(7,false),(35,false),(26,false),(11,true),(25,false)],[3617,3177,3422,1450,27,1126,622,1434,636,93]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(11,true),(25,false),(4,false),(71,true)],[3422,3177,3617,3626,3627,37,35,255,622,15,9,1450,624,27,1221,1382,3628,691,241,290]⟩))
          (.leaf (⟨[(14,false),(23,true),(5,true),(11,true),(25,false),(4,false),(71,true)],[3422,3177,3626,3623,280,605,507,994]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(43,true),(31,true),(12,false),(44,true),(13,false),(4,false),(71,true)],[3617,691,1555,168]⟩))
          (.leaf (⟨[(23,true),(17,false),(11,true),(25,false),(4,false),(71,true)],[3177,3617,3422,3623,282,3629,3626,3630,11,1172,715,399,180,1064,419,3631,1516,298,93]⟩)))
        (.fork 1
          (.leaf (⟨[(17,false),(11,true),(25,false),(4,false),(71,true)],[3422,3626,3623,3632,1004,1128,1051]⟩))
          (.leaf (⟨[(11,true),(25,false),(71,true),(4,false)],[3422,3177,3617,3623,3629,3633,35,143,192,180,141,467,2957,1126]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(17,false),(13,true),(44,false),(25,false),(4,false),(71,true)],[3177,3422,3617,3634,1112,1052,5,173,1227,1159,1000,730,3034,672]⟩))
          (.leaf (⟨[(14,false),(12,false),(52,true),(43,true),(17,false),(44,false),(4,false)],[3422,3617,1168,284,653]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(12,false),(52,true),(43,true),(44,false),(11,false),(71,true)],[3177,3617,485,783,898]⟩))
          (.fork 1
            (.leaf (⟨[(23,true),(12,false),(17,false),(44,false),(25,false),(4,false),(71,true)],[3422,3177,3617,3634,1052,1112,3636,605,419,82,150,972,999,3038,1142,948,455]⟩))
            (.leaf (⟨[(62,true),(32,false),(26,true),(43,true),(17,false),(13,true),(71,true)],[3177,3617,3422,455,1347,1272]⟩))))))

private def steps121 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(13,true),(44,false),(25,false),(4,false),(71,true)],[3617,3177,3422,3634,1052,1112,3635,3636,3637,3638,1128,118,504,934,773,467,3639,1086,1860,1307]⟩))
          (.leaf (⟨[(12,true),(17,true),(44,false),(25,false),(4,false),(71,true)],[3177,3617,37,255,562]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(5,true),(12,false),(17,true),(13,true),(44,false),(11,false),(25,false),(71,true)],[3422,3177,1168,1000,1229,361,924]⟩))
          (.leaf (⟨[(5,true),(12,false),(71,true),(17,true),(13,true),(44,false),(11,false),(25,false)],[3177,3617,3642,227,41,898]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(24,false),(26,true),(16,false),(14,false),(12,false),(11,false),(25,false)],[3422,3177,3617,1090,948,455]⟩))
          (.leaf (⟨[(14,false),(13,true),(44,false),(25,false),(4,false),(71,true)],[3617,3177,3422,3634,3640,3641,3643,1168,1000,104,189,65,116,3644,629,375,818]⟩)))
        (.fork 1
          (.leaf (⟨[(26,false),(8,false),(23,true),(14,true),(5,false),(12,false),(13,true),(44,false),(11,false),(25,false),(4,false)],[3177,3422,562,938,502,620,560,65,3038,948,536,1153]⟩))
          (.leaf (⟨[(23,true),(13,true),(44,false),(25,false),(4,false),(71,true)],[3617,3177,3422,3645,3634,3640,3641,3643,113,3646,467,2551,950,1097,985,818]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,false),(52,true),(23,false),(5,false),(17,true),(44,false),(11,false),(4,false),(71,true)],[3422,1086,822,1361]⟩))
          (.leaf (⟨[(13,true),(44,false),(25,false),(4,false),(71,true)],[3422,3177,3617,3634,3640,3641,3643,3647,1494,504,467,922,3648,455,1347,946]⟩)))
        (.fork 1
          (.leaf (⟨[(17,false),(44,false),(25,false),(4,false),(71,true)],[3422,3617,3634,3649,68,1002,282,1052,1112,3638,211,495,1068]⟩))
          (.leaf (⟨[(26,false),(44,false),(25,false),(4,false),(71,true)],[3422,3177,3617,3634,3649,68,1002,3650,3641,1170,417,888,1066,80,259,713,3408,3407,359]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(14,true),(35,true),(26,true),(34,false),(32,true),(11,false),(25,false)],[3177,3617,455,1267,946]⟩))
          (.leaf (⟨[(44,false),(25,false),(4,false),(71,true)],[3177,3617,3422,3634,3649,1002,68,3650,3641,1170,417,894,888,361,3651,147,437,1234,280,3652,1198,818,1373]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(13,true),(17,false),(44,true),(11,false),(4,false)],[3177,3617,5,185,82]⟩))
          (.fork 1
            (.leaf (⟨[(5,true),(12,false),(14,false),(52,true),(17,false),(25,false),(71,true)],[3177,3617,615,783,972,942,419]⟩))
            (.leaf (⟨[(13,true),(17,false),(25,false),(4,false),(71,true)],[3422,3617,3634,1112,3653,1339,3654,3655,158,104,715]⟩))))))

private def steps122 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(25,false),(4,false),(71,true)],[3422,3177,3617,3653,3634,1112,3656,68,282,715,615,783,900]⟩))
          (.leaf (⟨[(62,true),(12,true),(13,true),(25,false),(4,false),(71,true)],[3177,3617,3653,185,3657,255,37,5,566,3634,243,1347,58]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(13,true),(25,false),(4,false),(71,true)],[3177,3422,3617,3657,3653,3634,5,1223,185,37,500,502,13,3658,1090,1462,415]⟩))
          (.leaf (⟨[(22,true),(42,false),(62,true),(13,true),(25,false),(4,false),(71,true)],[3177,3657,3653,547,1037,512]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(16,true),(14,false),(23,true),(13,true),(25,false),(4,false),(71,true)],[3617,3177,3659,3634,1345,3660,874,976,407]⟩))
          (.leaf (⟨[(14,false),(23,true),(26,false),(5,true),(13,true),(25,false),(4,false),(71,true)],[3422,3617,3659,3634,1126,3661,1090,1258,415]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(43,true),(34,false),(14,true),(23,true),(12,false),(13,true),(17,true),(25,false),(71,true)],[1097,1347,950]⟩))
          (.leaf (⟨[(23,true),(26,false),(5,true),(13,true),(25,false),(4,false),(71,true)],[3422,3617,3659,3634,938,3657,3653,3662,1339,287,1289,828,3663,1516,958,415]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(26,false),(5,true),(13,true),(25,false),(4,false),(71,true)],[3422,3617,3177,3659,3653,3634,938,3664,934,783,395,787,488]⟩))
          (.leaf (⟨[(5,true),(13,true),(25,false),(4,false),(71,true)],[3177,3422,3617,3659,3657,3653,3634,3665,467,399,615,115,890,926,922,553,437,348,3661,1090,1258,415]⟩)))
        (.fork 1
          (.leaf (⟨[(26,false),(5,false),(25,false),(4,false),(71,true)],[3422,3177,3653,502,622,547]⟩))
          (.leaf (⟨[(13,true),(25,false),(4,false),(71,true)],[3617,3177,3653,3659,3666,3667,467,399,158,658,1339]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(4,false),(71,true)],[3617,3177,3634,3653,3657,3668,68,715,547,255,888,892,467,257,80]⟩))
          (.leaf (⟨[(11,true),(12,true),(44,false),(13,true),(35,false),(25,true),(4,false)],[3177,3422,3617,5,3,31,670,1386,730,427]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(44,false),(13,true),(4,false),(71,true)],[3177,3617,3422,3669,463,5,3670,1000,13,1386,500,153,3538,161,633,1482]⟩))
          (.fork 1
            (.leaf (⟨[(11,true),(12,false),(44,false),(13,true),(35,false),(25,true),(4,false)],[3617,3422,3177,3,1168,670,103,105,182]⟩))
            (.leaf (⟨[(5,true),(17,false),(22,true),(23,true),(12,false),(4,false),(71,true)],[3617,3669,617,365,194]⟩))))))

private def steps123 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(44,false),(13,true),(4,false),(71,true)],[3177,3617,3422,3669,463,3671,3672,934,898,1061,3673,284,670,997,389,838]⟩))
          (.leaf (⟨[(12,true),(13,true),(4,false),(71,true)],[3177,3617,3669,3674,1055,5,3654,29,255,70]⟩)))
        (.fork 1
          (.leaf (⟨[(62,true),(26,false),(14,false),(43,true),(44,true),(13,true),(25,true),(71,true)],[3422,1505,1347,1102]⟩))
          (.leaf (⟨[(5,true),(13,true),(4,false),(71,true)],[3177,3422,3617,3669,3674,1055,463,3675,934,427,617,728,387,997,194,1065,3676,1090,1258,415]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(16,true),(52,false),(34,true),(43,false),(5,false),(13,true),(71,true)],[3617,1345,799,814]⟩))
          (.leaf (⟨[(13,true),(4,false),(71,true)],[3177,3617,3422,3669,463,3674,1055,3675,934,3677,670,387,715,790,1229,419,346,3678,818,1399,954]⟩)))
        (.fork 1
          (.leaf (⟨[(16,false),(44,false),(4,false),(71,true)],[3177,3617,3422,3679,3669,463,1336,1234,423,467,419,1176,672,1002,1388,1390,2908,1482,1434,1497]⟩))
          (.leaf (⟨[(44,false),(4,false),(71,true)],[3177,3422,3617,3679,3669,463,3680,29,1170,192,423,141,832,1002,425]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(17,false),(5,true),(11,true),(12,true),(4,false),(71,true)],[3422,3177,3617,9,15,3669,31,29,3681,3679,463,1004,1298,1296,485,3544,1434,298,23]⟩))
          (.leaf (⟨[(62,true),(8,true),(43,false),(17,true),(11,true),(16,false),(12,true),(4,false)],[3617,3177,243,129,290]⟩)))
        (.fork 1
          (.leaf (⟨[(34,false),(43,false),(17,true),(32,false),(23,false),(7,false),(11,true),(16,false),(12,true),(35,false),(4,false)],[3617,728,3683,1434,804,23]⟩))
          (.leaf (⟨[(62,true),(34,true),(43,false),(17,true),(12,true),(4,false),(71,true)],[3177,3617,3669,29,243,1303,290]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(5,true),(11,true),(12,true),(4,false),(71,true)],[3617,3177,3669,31,29,3681,463,15,9,3682,1053,3684,3685,1434,23,21,290]⟩))
          (.leaf (⟨[(11,true),(12,true),(4,false),(71,true)],[3422,3177,3617,3669,29,3681,3679,463,31,3686,282,274,790,1053,37,423,1109,3685,1434,594,23]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(5,true),(12,true),(4,false),(71,true)],[3617,3177,3422,3679,3669,13,617,280]⟩))
          (.fork 1
            (.leaf (⟨[(17,false),(5,true),(12,true),(4,false),(71,true)],[3422,3617,3177,3688,3687,3681,3679,3669,463,932,1004,423,361,421,547,272,3473,1204,702,205]⟩))
            (.leaf (⟨[(5,true),(12,true),(4,false),(71,true)],[3177,3422,3617,3687,3669,29,3681,3679,463,3688,3689,37,968,80,421,717,3685,936,1086,1432,203]⟩))))))

private def steps124 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(4,false),(71,true)],[3177,3617,3422,3681,3679,3669,29,3687,3690,282,44,274,37,1491,502]⟩))
          (.leaf (⟨[(11,true),(4,false),(71,true)],[3177,3422,3617,3669,463,3679,3691,192,3681,141,1284,423,605,156,870,615,547,942,180,182,2908,1440,916,203]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false),(71,true)],[3177,3422,3617,3669,463,3679,3691,192,3692,934,617,605,282,274,145]⟩))
          (.leaf (⟨[(5,true),(52,true),(44,false),(11,true),(12,true),(71,true)],[3177,3617,3693,7,15,9,783,1388]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(23,true),(44,false),(11,true),(12,true),(25,false),(71,true)],[3617,3422,3177,3693,7,1488,3694,1,1109,13,605,419,1068,1178,1420,1418,2986,1476,1398,475]⟩))
          (.leaf (⟨[(44,false),(11,true),(12,true),(25,false),(71,true)],[3177,3422,3617,3693,1,7,3695,1494,1386,723]⟩)))
        (.fork 1
          (.leaf (⟨[(5,true),(44,true),(11,true),(12,true),(71,true)],[3177,3617,3693,719,1,7,15,835,1378]⟩))
          (.leaf (⟨[(62,true),(7,true),(44,true),(22,false),(25,false),(71,true)],[3617,3693,719,695,841,1392]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(35,false),(14,false),(11,true),(12,true),(25,false),(71,true)],[3177,3422,3617,3696,3697,3693,75,719,7,790,3698,1460,23,330]⟩))
          (.leaf (⟨[(62,true),(35,true),(34,false),(44,true),(22,false),(25,false),(4,true)],[3617,695,699,1392]⟩)))
        (.fork 1
          (.leaf (⟨[(13,true),(6,true),(35,true),(34,false),(11,true),(12,true),(71,true)],[3617,3693,7,1227,57,169,1394]⟩))
          (.leaf (⟨[(14,false),(11,true),(12,true),(25,false),(71,true)],[3177,3617,3696,3697,3693,75,719,7,3699,3700,330,3701,1036,23]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(25,false),(71,true)],[3177,3617,3422,3693,7,1,3696,75,3702,11,1172,1376,1339]⟩))
          (.leaf (⟨[(62,true),(35,true),(34,true),(14,false),(44,false),(12,true),(71,true)],[3617,3422,3693,699,1303,1330]⟩)))
        (.fork 1
          (.leaf (⟨[(23,true),(44,false),(12,true),(25,false),(71,true)],[3617,3422,3177,3703,3693,13,1000,5,367,3509,1176,3704,1326,1322,475]⟩))
          (.fork 1
            (.leaf (⟨[(44,false),(12,true),(25,false),(71,true)],[3177,3617,3422,3703,3693,3705,1002,1494,5,555,723,175,173,1488,968,1386,622,659]⟩))
            (.leaf (⟨[(12,true),(25,false),(71,true)],[3422,3177,3617,3693,3703,3706,719,187,964,1112,783,395,3700,1287,1024,330,697]⟩))))))

private def steps125 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(23,true),(44,false),(11,true),(12,false),(4,true)],[3617,3177,3422,43,3,1168]⟩))
          (.leaf (⟨[(23,true),(44,false),(4,true),(11,true),(12,false)],[3422,3617,3177,3708,1170,363,11,1168]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(11,true),(25,false),(71,true)],[3617,3177,3422,3707,3693,3709,3520,3573,3,1168]⟩))
          (.leaf (⟨[(11,true),(25,false),(71,true)],[3422,3617,3177,3707,3693,3710,719,75,972,1280,399,835,1119,930,216,1491,3698,894,892,1192,330,295]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(14,false),(23,true),(44,false),(11,false),(12,false),(25,false),(4,true)],[3422,3177,3617,1000,367,926,924,419]⟩))
          (.leaf (⟨[(23,true),(44,false),(25,false),(71,true)],[3422,3617,3177,3711,3707,3693,3712,43,3509,1170,467,363,902]⟩)))
        (.fork 1
          (.leaf (⟨[(44,false),(25,false),(71,true)],[3422,3617,3711,3707,3693,3713,1494,934,723]⟩))
          (.leaf (⟨[(62,true),(43,true),(14,false),(13,true),(44,true),(71,true)],[3617,3422,3693,723,695,1347,1270]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true),(23,true),(25,false),(71,true)],[3177,3617,3693,3714,719,3711,3707,43,924,367,363,892,886,309,555,723,116,3715,958,1460,415]⟩))
          (.leaf (⟨[(23,true),(25,false),(71,true)],[3617,3693,3714,719,3711,3707,3716,894,367,1491,926]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(71,true)],[3422,3617,3177,3693,3707,3711,3714,719,3717,934,723,395,886]⟩))
          (.leaf (⟨[(62,true),(23,true),(7,false),(11,true),(16,false),(12,true)],[3177,3422,3617,15,346,13,243,1085,326]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true),(12,true),(71,true)],[3177,3422,3617,3718,29,463,3693,7,31,1,1386,13,1294,419,3719,1402,860,23]⟩))
          (.leaf (⟨[(23,true),(12,true),(71,true)],[3422,3617,3177,3720,3718,29,3693,551,13,1000,3462,5]⟩)))
        (.fork 1
          (.leaf (⟨[(12,true),(71,true)],[3177,3422,3617,3693,3718,551,463,3720,3721,1002,5,1000,1388,155]⟩))
          (.fork 1
            (.leaf (⟨[(14,false),(22,true),(11,true),(71,true)],[3617,3177,3422,3693,3718,557,3722,551,463,1168,228,3,361,1170]⟩))
            (.leaf (⟨[(22,true),(11,true),(71,true)],[3177,3617,3422,3722,3693,3718,551,391,557,3723,11,1170,792,69]⟩))))))

private def steps126 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(62,true),(11,true),(71,true)],[3177,3617,3422,3693,3718,551,463,3722,3709,3724,1386,385,3,1234,1388,11,1008,455,1141,1270]⟩))
          (.leaf (⟨[(11,true),(71,true)],[3422,3177,3617,3722,3693,3718,551,463,3709,3724,1386,1388,3,387,385,11,1008,1004,1234,147,494,3725,1326,1202,641]⟩)))
        (.fork 1
          (.leaf (⟨[(71,true)],[3617,3422,3177,3693,3718,463,551,3722,3726,898,934,367,391,938,1550,555]⟩))
          (.leaf (⟨[(62,false)],[3727,2108]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(13,true)],[3727,2438]⟩))
          (.leaf (⟨[(23,true),(44,false),(4,false),(12,true),(11,true)],[3617,3177,3728,3422,13,15,284,131,1085,820]⟩)))
        (.fork 1
          (.leaf (⟨[(14,false),(44,false),(4,false),(12,true),(11,true)],[3422,3729,3617,3730,280,1008,39]⟩))
          (.leaf (⟨[(44,false),(25,false),(4,false),(12,true),(11,true)],[3177,3617,3728,3422,3727,3730,3731,11,1446,451,1263,1514]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(25,false),(4,false),(11,true),(12,true)],[3617,3177,3729,3422,3727,3732,2520,556,33,39,558,1062,1006,97,213,1454]⟩))
          (.leaf (⟨[(4,false),(12,true),(11,true)],[3177,3617,3727,3729,3728,3733,29,31,308,310,33,3683,1230,387]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(12,true),(11,true)],[3729,3727,3177,3617,3734,1,7,1060,1414,35]⟩))
          (.leaf (⟨[(4,true),(12,true),(11,true)],[3422,3729,3617,3177,3728,3727,7,3735,29,31,1062,3719,37,1004]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true),(11,true)],[3734,3736]⟩))
          (.leaf (⟨[(44,false),(25,false),(4,false),(11,true)],[3727,3422,3177,3728,3617,3729,3737,1170,1222,11,3597,1334,280,383,129,749,980]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(4,false),(11,true)],[3177,3617,3729,3727,3737,3738,2520,556,894,1060,717,35,1226]⟩))
          (.fork 1
            (.leaf (⟨[(44,false),(25,true),(4,false),(12,false)],[3422,3729,3617,3177,3727,1170,1222,423,421,834]⟩))
            (.leaf (⟨[(14,false),(44,true),(25,true),(4,false)],[3727,3729,3422,3177,1334,280,549]⟩))))))

private def steps127 : Tree Step :=
  .fork 8
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(4,false),(11,true)],[3617,3727,3422,3729,3177,3737,3739,3740,3741,11,1278,156,103]⟩))
          (.leaf (⟨[(44,false),(25,false),(11,true)],[3729,3177,3422,3727,3617,3742,3737,1170,3709,11,1494,3155,655]⟩)))
        (.fork 1
          (.leaf (⟨[(25,false),(11,true)],[3177,3729,3727,3742,3743,2520,75,1060]⟩))
          (.leaf (⟨[(44,false),(11,true)],[3422,3177,3617,3729,3727,3744,3737,1170,423,11,1338]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(11,true)],[3727,3617,3177,3728,3729,3737,3742,3745,2520,695,527,882]⟩))
          (.leaf (⟨[(44,true)],[3746,3727,2547]⟩)))
        (.fork 1
          (.leaf (⟨[(23,false)],[3746,3747,3422,3729,1002]⟩))
          (.leaf (⟨[(25,false)],[3747,3727,3729,3746,1054]⟩)))))
    (.fork 4
      (.fork 2
        (.fork 1
          (.leaf (⟨[(12,true)],[3727,3749,3729,3747,3748,3728,3177,3617,3422,3746,13,29,1334,1338,3462,387,423,280,1178,241,581,37,1092]⟩))
          (.leaf (⟨[(32,false)],[3750,3729,3747,3422,1170]⟩)))
        (.fork 1
          (.leaf (⟨[(4,false)],[3750,3747,3749,3740]⟩))
          (.leaf (⟨[(22,true)],[3751,3752,3617,3748,367]⟩))))
      (.fork 2
        (.fork 1
          (.leaf (⟨[(31,true)],[3751,3748,3177,3752,363]⟩))
          (.leaf (⟨[(35,false)],[3753,3747,3750,3746,898]⟩)))
        (.fork 1
          (.leaf (⟨[(15,true)],[3753,3746,3748,3754,3422,3747,3727,2271]⟩))
          (.fork 1
            (.leaf (⟨[(24,true)],[3755,3617,3728,3177,451]⟩))
            (.leaf (⟨[],[3757,3756,3753,3754,3750,880]⟩))))))

def steps : Tree Step := (.fork 1087 (.fork 543 (.fork 271 (.fork 135 (.fork 67 (.fork 33 (.fork 16 steps000 steps001) (.fork 17 steps002 steps003)) (.fork 34 (.fork 17 steps004 steps005) (.fork 17 steps006 steps007))) (.fork 68 (.fork 34 (.fork 17 steps008 steps009) (.fork 17 steps010 steps011)) (.fork 34 (.fork 17 steps012 steps013) (.fork 17 steps014 steps015)))) (.fork 136 (.fork 68 (.fork 34 (.fork 17 steps016 steps017) (.fork 17 steps018 steps019)) (.fork 34 (.fork 17 steps020 steps021) (.fork 17 steps022 steps023))) (.fork 68 (.fork 34 (.fork 17 steps024 steps025) (.fork 17 steps026 steps027)) (.fork 34 (.fork 17 steps028 steps029) (.fork 17 steps030 steps031))))) (.fork 272 (.fork 136 (.fork 68 (.fork 34 (.fork 17 steps032 steps033) (.fork 17 steps034 steps035)) (.fork 34 (.fork 17 steps036 steps037) (.fork 17 steps038 steps039))) (.fork 68 (.fork 34 (.fork 17 steps040 steps041) (.fork 17 steps042 steps043)) (.fork 34 (.fork 17 steps044 steps045) (.fork 17 steps046 steps047)))) (.fork 136 (.fork 68 (.fork 34 (.fork 17 steps048 steps049) (.fork 17 steps050 steps051)) (.fork 34 (.fork 17 steps052 steps053) (.fork 17 steps054 steps055))) (.fork 68 (.fork 34 (.fork 17 steps056 steps057) (.fork 17 steps058 steps059)) (.fork 34 (.fork 17 steps060 steps061) (.fork 17 steps062 steps063)))))) (.fork 544 (.fork 272 (.fork 136 (.fork 68 (.fork 34 (.fork 17 steps064 steps065) (.fork 17 steps066 steps067)) (.fork 34 (.fork 17 steps068 steps069) (.fork 17 steps070 steps071))) (.fork 68 (.fork 34 (.fork 17 steps072 steps073) (.fork 17 steps074 steps075)) (.fork 34 (.fork 17 steps076 steps077) (.fork 17 steps078 steps079)))) (.fork 136 (.fork 68 (.fork 34 (.fork 17 steps080 steps081) (.fork 17 steps082 steps083)) (.fork 34 (.fork 17 steps084 steps085) (.fork 17 steps086 steps087))) (.fork 68 (.fork 34 (.fork 17 steps088 steps089) (.fork 17 steps090 steps091)) (.fork 34 (.fork 17 steps092 steps093) (.fork 17 steps094 steps095))))) (.fork 272 (.fork 136 (.fork 68 (.fork 34 (.fork 17 steps096 steps097) (.fork 17 steps098 steps099)) (.fork 34 (.fork 17 steps100 steps101) (.fork 17 steps102 steps103))) (.fork 68 (.fork 34 (.fork 17 steps104 steps105) (.fork 17 steps106 steps107)) (.fork 34 (.fork 17 steps108 steps109) (.fork 17 steps110 steps111)))) (.fork 136 (.fork 68 (.fork 34 (.fork 17 steps112 steps113) (.fork 17 steps114 steps115)) (.fork 34 (.fork 17 steps116 steps117) (.fork 17 steps118 steps119))) (.fork 68 (.fork 34 (.fork 17 steps120 steps121) (.fork 17 steps122 steps123)) (.fork 34 (.fork 17 steps124 steps125) (.fork 17 steps126 steps127)))))))

end Erdos556External.C5NineMatchingData
