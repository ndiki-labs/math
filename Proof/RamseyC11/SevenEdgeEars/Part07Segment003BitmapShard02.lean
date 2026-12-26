module
import all RamseyC11.TriangleSevenEarLifts
import Lean
import all RamseyC11.SevenEdgeEars.Part04
import all RamseyC11.SevenEdgeEars.Part05
import all RamseyC11.SevenEdgeEars.Part06
import all RamseyC11.SevenEdgeEars.Part01
import all RamseyC11.SevenEdgeEars.Part02
import all RamseyC11.SevenEdgeEars.Part03

import all RamseyC11.SevenEdgeEars.Part07Segment002


import all RamseyC11.SevenEdgeEars.Part07Segment003Context

section
namespace RamseyC11.CliqueProfiles.SevenBitmap

open RamseyC9 K6EarCores SixEarExtension RamseyC11.CliqueProfiles.Ear3Length7

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

def row85 : ShortRow := ⟨35577160223, [0, 1, 4, 6, 8], false, [4994226144001, 7906708374546, 7906846736992, 7906710340105, 7924462814080, 7906710340618, 7906711077400, 7908356686528, 8053311832836, 7906708374033, 7906720907824, 7779507667776, 5854288577282, 7906844770896], [519], [(3, 0), (5, 1), (6, 2), (20, 3), (33, 4), (34, 5), (35, 4), (37, 4), (38, 5), (65, 6), (66, 7), (67, 6), (68, 8), (69, 6), (70, 8), (72, 9), (76, 8), (129, 10), (130, 11), (131, 12), (133, 13), (134, 14), (144, 15), (148, 15), (161, 4), (162, 5), (163, 4), (165, 4), (166, 5), (264, 16), (272, 17), (288, 18), (296, 16)]⟩
def bank85 : Array TriangleSevenLiftSeed := #[liftSeeds12[12]'(by decide), liftSeeds14[19]'(by decide), liftSeeds16[6]'(by decide), liftSeeds3[17]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[25]'(by decide), liftSeeds7[10]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked85 : row85.checked bank85 = true := by decide +kernel

def row86 : ShortRow := ⟨35577160247, [0, 3, 4, 6, 8], false, [4994226144001, 7906708374546, 7906846737504, 7906710340105, 7924462814592, 7906710340618, 7906711077912, 7908356687040, 8053311833348, 7906708374033, 7906720908336, 7779507668288, 7193249400066, 7906844771408], [519], [(3, 0), (5, 1), (12, 2), (20, 3), (33, 4), (35, 4), (37, 4), (40, 5), (44, 5), (65, 6), (66, 7), (67, 6), (68, 8), (69, 6), (70, 8), (72, 9), (76, 8), (129, 10), (131, 11), (133, 12), (136, 13), (140, 13), (144, 14), (148, 14), (161, 4), (163, 4), (165, 4), (168, 13), (172, 13), (264, 15), (272, 16), (288, 17), (296, 15)]⟩
def bank86 : Array TriangleSevenLiftSeed := #[liftSeeds12[13]'(by decide), liftSeeds14[20]'(by decide), liftSeeds1[23]'(by decide), liftSeeds3[17]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked86 : row86.checked bank86 = true := by decide +kernel

def row87 : ShortRow := ⟨35577160343, [8], true, [5123075162881, 7779507668288, 7924462814592, 8053311833348, 7906708374546, 7906720785448, 7906710340618, 7906711077912, 7906720908336], [], [(256, 0), (258, 1), (264, 2), (272, 3), (288, 4), (290, 5)]⟩
def bank87 : Array TriangleSevenLiftSeed := #[liftSeeds25[23]'(by decide), liftSeeds9[4]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked87 : row87.checked bank87 = true := by decide +kernel

def row88 : ShortRow := ⟨35577162263, [8], true, [4994226144001, 7779507668288, 7924462814592, 8053311833348, 7906708374546, 7906710340618, 7906711077912, 7906720908336], [], [(256, 0), (258, 1), (264, 2), (272, 3), (288, 4), (290, 5), (296, 2)]⟩
def bank88 : Array TriangleSevenLiftSeed := #[liftSeeds25[24]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked88 : row88.checked bank88 = true := by decide +kernel

def row89 : ShortRow := ⟨35577217551, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank89 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked89 : row89.checked bank89 = true := by decide +kernel

def row90 : ShortRow := ⟨35577217559, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7779507668288, 7908254082184, 7779405063432], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 9), (65, 10), (66, 11), (67, 10), (68, 12), (69, 10), (70, 12), (72, 13), (76, 12), (80, 14), (81, 10), (82, 15), (83, 10), (84, 12), (85, 10), (86, 12), (129, 16), (131, 17), (133, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (163, 7), (165, 7), (258, 20), (272, 21), (274, 21), (288, 22), (290, 23)]⟩
def bank90 : Array TriangleSevenLiftSeed := #[liftSeeds12[18]'(by decide), liftSeeds14[25]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[4]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[0]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[8]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked90 : row90.checked bank90 = true := by decide +kernel

def row91 : ShortRow := ⟨35577217567, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank91 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked91 : row91.checked bank91 = true := by decide +kernel

def row92 : ShortRow := ⟨35577217583, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank92 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked92 : row92.checked bank92 = true := by decide +kernel

def row93 : ShortRow := ⟨35577217591, [5], true, [7193352004896, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank93 : Array TriangleSevenLiftSeed := #[liftSeeds20[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked93 : row93.checked bank93 = true := by decide +kernel

def row94 : ShortRow := ⟨35577217687, [5], true, [7906720785448, 7906720908336, 7906846737504, 4994226144001, 7924462814592, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 5), (290, 2)]⟩
def bank94 : Array TriangleSevenLiftSeed := #[liftSeeds20[16]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked94 : row94.checked bank94 = true := by decide +kernel

def row95 : ShortRow := ⟨35577217807, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank95 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked95 : row95.checked bank95 = true := by decide +kernel

def row96 : ShortRow := ⟨35577217815, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 7906710340105, 7924462814592, 7339850892552], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 6), (290, 2)]⟩
def bank96 : Array TriangleSevenLiftSeed := #[liftSeeds20[17]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked96 : row96.checked bank96 = true := by decide +kernel

def row97 : ShortRow := ⟨35577217823, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank97 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked97 : row97.checked bank97 = true := by decide +kernel

def row98 : ShortRow := ⟨35577217839, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank98 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked98 : row98.checked bank98 = true := by decide +kernel

def row99 : ShortRow := ⟨35577217847, [5], true, [7193352004896, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank99 : Array TriangleSevenLiftSeed := #[liftSeeds20[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked99 : row99.checked bank99 = true := by decide +kernel

def row100 : ShortRow := ⟨35577219607, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 7906710340105, 7924462814592, 7779405063432], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 6), (290, 2)]⟩
def bank100 : Array TriangleSevenLiftSeed := #[liftSeeds20[18]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked100 : row100.checked bank100 = true := by decide +kernel

def row101 : ShortRow := ⟨35577219735, [5], true, [7906720785448, 7906720908336, 7906846737504, 4994226144001, 7924462814592, 8053311833348], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2), (288, 5), (290, 2)]⟩
def bank101 : Array TriangleSevenLiftSeed := #[liftSeeds20[16]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked101 : row101.checked bank101 = true := by decide +kernel

def row102 : ShortRow := ⟨35577221655, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7908254082184, 7906711077912, 7924462814592, 7779405063432, 7779507668288], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 9), (65, 10), (66, 11), (67, 10), (68, 12), (69, 10), (70, 12), (72, 13), (76, 12), (80, 14), (81, 10), (82, 15), (83, 10), (84, 12), (85, 10), (86, 12), (129, 16), (131, 17), (133, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (163, 7), (165, 7), (258, 20), (288, 21), (290, 22)]⟩
def bank102 : Array TriangleSevenLiftSeed := #[liftSeeds12[16]'(by decide), liftSeeds14[23]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[21]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked102 : row102.checked bank102 = true := by decide +kernel

def row103 : ShortRow := ⟨35577221911, [7], true, [7908254082184, 7908356687040, 7924462814592, 7906720908336], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 11), (165, 9), (166, 10)]⟩
def bank103 : Array TriangleSevenLiftSeed := #[liftSeeds32[5]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[14]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked103 : row103.checked bank103 = true := by decide +kernel

def row104 : ShortRow := ⟨35577225751, [3], true, [7779405063432, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 7906846737504], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5)]⟩
def bank104 : Array TriangleSevenLiftSeed := #[liftSeeds17[7]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[4]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked104 : row104.checked bank104 = true := by decide +kernel

def row105 : ShortRow := ⟨35577250327, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank105 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked105 : row105.checked bank105 = true := by decide +kernel

def row106 : ShortRow := ⟨35577250335, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank106 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked106 : row106.checked bank106 = true := by decide +kernel

def row107 : ShortRow := ⟨35577250359, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank107 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked107 : row107.checked bank107 = true := by decide +kernel

def row108 : ShortRow := ⟨35577250583, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank108 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked108 : row108.checked bank108 = true := by decide +kernel

def row109 : ShortRow := ⟨35577250591, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank109 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked109 : row109.checked bank109 = true := by decide +kernel

def row110 : ShortRow := ⟨35577250615, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank110 : Array TriangleSevenLiftSeed := #[liftSeeds33[11]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked110 : row110.checked bank110 = true := by decide +kernel

def row111 : ShortRow := ⟨35577283095, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7779507668288, 7633042572576], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (163, 7), (165, 7), (168, 18), (172, 18), (258, 20), (264, 21), (272, 22), (274, 22)]⟩
def bank111 : Array TriangleSevenLiftSeed := #[liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked111 : row111.checked bank111 = true := by decide +kernel

def row112 : ShortRow := ⟨35577283103, [3, 4, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 7906711077400, 5854288577282, 7924462814080, 7779507667776, 7633042572064], [519], [(12, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (40, 8), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 10), (83, 9), (84, 11), (85, 9), (86, 11), (136, 14), (140, 14), (144, 15), (145, 15), (146, 15), (147, 15), (148, 15), (149, 15), (150, 15), (160, 16), (161, 5), (162, 6), (163, 5), (164, 16), (165, 5), (166, 6), (168, 14), (172, 14), (264, 17), (272, 18)]⟩
def bank112 : Array TriangleSevenLiftSeed := #[liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds31[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked112 : row112.checked bank112 = true := by decide +kernel

def row113 : ShortRow := ⟨35577283127, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7193249400066, 7924462814592, 7779507668288, 7633042572576], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (163, 7), (165, 7), (168, 18), (172, 18), (264, 20), (272, 21)]⟩
def bank113 : Array TriangleSevenLiftSeed := #[liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked113 : row113.checked bank113 = true := by decide +kernel

def row114 : ShortRow := ⟨35577283223, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7779507668288, 7906720785448, 7633042572576], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (72, 11), (76, 10), (80, 12), (81, 8), (82, 13), (83, 8), (84, 10), (85, 8), (86, 10), (129, 14), (131, 15), (133, 16), (136, 17), (140, 17), (144, 18), (145, 18), (146, 18), (147, 18), (148, 18), (149, 18), (150, 18), (161, 7), (163, 7), (165, 7), (258, 19), (264, 20), (272, 21), (274, 21)]⟩
def bank114 : Array TriangleSevenLiftSeed := #[liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked114 : row114.checked bank114 = true := by decide +kernel

def row115 : ShortRow := ⟨35577283351, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7779507668288, 7633042572576, 7339850892552], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (163, 7), (165, 7), (168, 18), (172, 18), (258, 20), (272, 21), (274, 21)]⟩
def bank115 : Array TriangleSevenLiftSeed := #[liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[28]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked115 : row115.checked bank115 = true := by decide +kernel

def row116 : ShortRow := ⟨35577283359, [0], true, [4994226144001, 7906710340105, 7906720907824, 7908356686528, 7906846736992], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank116 : Array TriangleSevenLiftSeed := #[liftSeeds28[16]'(by decide), liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked116 : row116.checked bank116 = true := by decide +kernel

def row117 : ShortRow := ⟨35577283383, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9), (161, 4), (163, 4), (165, 4)]⟩
def bank117 : Array TriangleSevenLiftSeed := #[liftSeeds28[17]'(by decide), liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked117 : row117.checked bank117 = true := by decide +kernel

def row118 : ShortRow := ⟨35577283479, [3], true, [7339850892552, 7906710340105, 7906710340618, 7906711077912, 7906720785448, 7908356687040], [], [(8, 0), (12, 1), (72, 2), (76, 3), (136, 4), (140, 4)]⟩
def bank118 : Array TriangleSevenLiftSeed := #[liftSeeds30[8]'(by decide), liftSeeds1[23]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked118 : row118.checked bank118 = true := by decide +kernel

def row119 : ShortRow := ⟨35577285143, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7779507668288, 7924462814592], [519], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 0), (21, 1), (22, 2), (80, 3), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (272, 8), (274, 8)]⟩
def bank119 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked119 : row119.checked bank119 = true := by decide +kernel

def row120 : ShortRow := ⟨35577285271, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7779507668288, 7924462814592], [519], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 0), (21, 1), (22, 2), (80, 3), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (272, 8), (274, 8)]⟩
def bank120 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked120 : row120.checked bank120 = true := by decide +kernel

def row121 : ShortRow := ⟨35577285399, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2), (168, 5), (172, 5)]⟩
def bank121 : Array TriangleSevenLiftSeed := #[liftSeeds20[14]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked121 : row121.checked bank121 = true := by decide +kernel

def row122 : ShortRow := ⟨35577285527, [5], true, [7633042572576, 7906720785448, 7906720908336, 7906846737504], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (160, 3), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank122 : Array TriangleSevenLiftSeed := #[liftSeeds20[14]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked122 : row122.checked bank122 = true := by decide +kernel

def row123 : ShortRow := ⟨35577287191, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7633042572576, 7906711077912, 7779507668288, 7924462814592], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (163, 7), (165, 7), (168, 18), (172, 18), (258, 20), (264, 21)]⟩
def bank123 : Array TriangleSevenLiftSeed := #[liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked123 : row123.checked bank123 = true := by decide +kernel

def row124 : ShortRow := ⟨35577291287, [7], true, [7908356687040, 7924462814592, 7906708374033, 7906710340618, 7906720908336, 7906710340105, 7906708374546, 7906711077912], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (144, 7), (148, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 8), (165, 9), (166, 10), (168, 6), (172, 6)]⟩
def bank124 : Array TriangleSevenLiftSeed := #[liftSeeds24[2]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked124 : row124.checked bank124 = true := by decide +kernel

def row125 : ShortRow := ⟨35577291295, [0], true, [4994226144001, 7906708374033, 7906710340105, 7906846736992, 7908356686528], [519], [(1, 0), (3, 1), (5, 2), (33, 3), (35, 3), (37, 3), (65, 4), (67, 4), (69, 4), (129, 5), (131, 6), (133, 7), (161, 3), (163, 3), (165, 3)]⟩
def bank125 : Array TriangleSevenLiftSeed := #[liftSeeds10[6]'(by decide), liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked125 : row125.checked bank125 = true := by decide +kernel

def row126 : ShortRow := ⟨35577291319, [1], true, [7193249400066, 7906708374546, 7906710340618, 7906846737504, 7908356687040], [519], [(2, 0), (3, 1), (6, 0), (34, 2), (35, 3), (38, 2), (66, 4), (67, 5), (70, 6), (130, 7), (131, 8), (134, 9), (162, 2), (163, 3), (166, 2)]⟩
def bank126 : Array TriangleSevenLiftSeed := #[liftSeeds11[1]'(by decide), liftSeeds12[19]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[17]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[7]'(by decide)]
theorem checked126 : row126.checked bank126 = true := by decide +kernel

def row127 : ShortRow := ⟨35577348623, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank127 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked127 : row127.checked bank127 = true := by decide +kernel

def row128 : ShortRow := ⟨35577348631, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7779507668288, 7908254082184, 7633042572576, 7779405063432], [519, 582], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 9), (65, 10), (66, 11), (67, 10), (68, 12), (69, 10), (72, 13), (76, 12), (80, 14), (81, 10), (82, 15), (83, 10), (84, 12), (85, 10), (129, 16), (131, 17), (133, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (163, 7), (165, 7), (258, 20), (272, 21), (274, 21)]⟩
def bank128 : Array TriangleSevenLiftSeed := #[liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[8]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked128 : row128.checked bank128 = true := by decide +kernel

def row129 : ShortRow := ⟨35577348639, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank129 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked129 : row129.checked bank129 = true := by decide +kernel

def row130 : ShortRow := ⟨35577348655, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank130 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked130 : row130.checked bank130 = true := by decide +kernel

def row131 : ShortRow := ⟨35577348663, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank131 : Array TriangleSevenLiftSeed := #[liftSeeds20[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked131 : row131.checked bank131 = true := by decide +kernel

def row132 : ShortRow := ⟨35577348759, [5], true, [7633042572576, 7906720785448, 7906720908336, 7906846737504], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank132 : Array TriangleSevenLiftSeed := #[liftSeeds20[16]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked132 : row132.checked bank132 = true := by decide +kernel

def row133 : ShortRow := ⟨35577348879, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (166, 2)]⟩
def bank133 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide)]
theorem checked133 : row133.checked bank133 = true := by decide +kernel

def row134 : ShortRow := ⟨35577348887, [7], true, [7908254082184, 7908356687040, 7924462814592, 7906720908336], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 11), (165, 9), (166, 10)]⟩
def bank134 : Array TriangleSevenLiftSeed := #[liftSeeds32[6]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide)]
theorem checked134 : row134.checked bank134 = true := by decide +kernel

def row135 : ShortRow := ⟨35577348895, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank135 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked135 : row135.checked bank135 = true := by decide +kernel

def row136 : ShortRow := ⟨35577348911, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (166, 2)]⟩
def bank136 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds5[1]'(by decide), liftSeeds8[19]'(by decide)]
theorem checked136 : row136.checked bank136 = true := by decide +kernel

def row137 : ShortRow := ⟨35577348919, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank137 : Array TriangleSevenLiftSeed := #[liftSeeds20[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked137 : row137.checked bank137 = true := by decide +kernel

def row138 : ShortRow := ⟨35577350679, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank138 : Array TriangleSevenLiftSeed := #[liftSeeds20[5]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked138 : row138.checked bank138 = true := by decide +kernel

def row139 : ShortRow := ⟨35577350807, [5], true, [7633042572576, 7906720785448, 7906720908336, 7906846737504], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (160, 4), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (166, 2)]⟩
def bank139 : Array TriangleSevenLiftSeed := #[liftSeeds20[5]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked139 : row139.checked bank139 = true := by decide +kernel

def row140 : ShortRow := ⟨35577352727, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7908254082184, 7633042572576, 7906711077912, 7779507668288, 7924462814592, 7779405063432], [519, 582], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 9), (65, 10), (66, 11), (67, 10), (68, 12), (69, 10), (72, 13), (76, 12), (80, 14), (81, 10), (82, 15), (83, 10), (84, 12), (85, 10), (129, 16), (131, 17), (133, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (163, 7), (165, 7), (258, 20)]⟩
def bank140 : Array TriangleSevenLiftSeed := #[liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[21]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide)]
theorem checked140 : row140.checked bank140 = true := by decide +kernel

def row141 : ShortRow := ⟨35577356823, [3], true, [7779405063432, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 7906846737504], [], [(8, 0), (12, 1), (40, 2), (44, 3), (72, 4), (76, 5)]⟩
def bank141 : Array TriangleSevenLiftSeed := #[liftSeeds16[30]'(by decide), liftSeeds1[18]'(by decide), liftSeeds5[4]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked141 : row141.checked bank141 = true := by decide +kernel

def row142 : ShortRow := ⟨35577414167, [0], true, [4994226144001, 7906643493409, 7906710340105, 7908289840272, 7908356687040], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (65, 2), (67, 2), (69, 2), (81, 2), (83, 2), (85, 2), (129, 0), (131, 3), (133, 4)]⟩
def bank142 : Array TriangleSevenLiftSeed := #[liftSeeds0[15]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked142 : row142.checked bank142 = true := by decide +kernel

def row143 : ShortRow := ⟨35577414175, [0], true, [4994226144001, 7906643493409, 7906710340105, 7908289839760, 7908356686528], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (65, 2), (67, 2), (69, 2), (81, 2), (83, 2), (85, 2), (129, 0), (131, 3), (133, 4)]⟩
def bank143 : Array TriangleSevenLiftSeed := #[liftSeeds0[15]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked143 : row143.checked bank143 = true := by decide +kernel

def row144 : ShortRow := ⟨35577414199, [0], true, [4994226144001, 7906643493409, 7906710340105, 7908289840272, 7908356687040], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (65, 2), (67, 2), (69, 2), (81, 2), (83, 2), (85, 2), (129, 0), (131, 3), (133, 4)]⟩
def bank144 : Array TriangleSevenLiftSeed := #[liftSeeds0[15]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked144 : row144.checked bank144 = true := by decide +kernel

def row145 : ShortRow := ⟨35577416215, [0], true, [5268030309121, 7906643493409, 7906710340105, 7908289840272, 7908356687040], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (65, 2), (67, 2), (69, 2), (81, 2), (83, 2), (85, 2), (129, 3), (131, 4), (133, 5)]⟩
def bank145 : Array TriangleSevenLiftSeed := #[liftSeeds0[15]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked145 : row145.checked bank145 = true := by decide +kernel

def row146 : ShortRow := ⟨35577422359, [0], true, [4994226144001, 7906643493409, 7906708374033, 7906710340105, 7908356687040], [519], [(1, 0), (3, 0), (5, 0), (65, 1), (67, 1), (69, 1), (129, 0), (131, 2), (133, 3)]⟩
def bank146 : Array TriangleSevenLiftSeed := #[liftSeeds0[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide)]
theorem checked146 : row146.checked bank146 = true := by decide +kernel

def row147 : ShortRow := ⟨35577424407, [8], true, [5268030309121, 7779440821520, 7779507668288, 7924462814592, 8053311833348, 7906643493922, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (296, 2)]⟩
def bank147 : Array TriangleSevenLiftSeed := #[liftSeeds25[24]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked147 : row147.checked bank147 = true := by decide +kernel

def row148 : ShortRow := ⟨35577545239, [4], true, [7779440821520, 7906711077912, 7906720908336, 7908289840272], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (81, 6), (82, 7), (83, 6), (84, 8), (85, 6), (86, 8)]⟩
def bank148 : Array TriangleSevenLiftSeed := #[liftSeeds1[30]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked148 : row148.checked bank148 = true := by decide +kernel

def row149 : ShortRow := ⟨35577545247, [4], true, [7779440821008, 7906711077400, 7906720907824, 7908289839760], [519], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 2), (21, 1), (22, 3), (80, 4), (81, 5), (82, 6), (83, 5), (84, 7), (85, 5), (86, 7)]⟩
def bank149 : Array TriangleSevenLiftSeed := #[liftSeeds1[30]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked149 : row149.checked bank149 = true := by decide +kernel

def row150 : ShortRow := ⟨35577545271, [4], true, [7779440821520, 7906711077912, 7906720908336, 7908289840272], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (81, 6), (82, 7), (83, 6), (84, 8), (85, 6), (86, 8)]⟩
def bank150 : Array TriangleSevenLiftSeed := #[liftSeeds1[30]'(by decide), liftSeeds2[21]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked150 : row150.checked bank150 = true := by decide +kernel

def row151 : ShortRow := ⟨35577547287, [7], true, [7908289840272, 7908356687040, 7924462814592, 7906643493409, 7906710340618, 7906643493922, 7906710340105], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (160, 7), (164, 7), (168, 6), (172, 6)]⟩
def bank151 : Array TriangleSevenLiftSeed := #[liftSeeds23[30]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked151 : row151.checked bank151 = true := by decide +kernel

def row152 : ShortRow := ⟨35577553439, [4], true, [7633040605968, 7906708374033, 7906708374546, 7906711077400, 7906720907824, 7906844770896, 7908289839760], [], [(16, 0), (20, 1)]⟩
def bank152 : Array TriangleSevenLiftSeed := #[liftSeeds1[30]'(by decide), liftSeeds3[20]'(by decide)]
theorem checked152 : row152.checked bank152 = true := by decide +kernel

def row153 : ShortRow := ⟨35577553463, [4], true, [7633040606480, 7906708374033, 7906708374546, 7906711077912, 7906720908336, 7906844771408, 7908289840272], [], [(16, 0), (20, 1)]⟩
def bank153 : Array TriangleSevenLiftSeed := #[liftSeeds1[30]'(by decide), liftSeeds3[20]'(by decide)]
theorem checked153 : row153.checked bank153 = true := by decide +kernel

def row154 : ShortRow := ⟨35577555479, [4], true, [7633040606480, 7906708374033, 7906708374546, 7906711077912, 7906720908336, 7906844771408, 7908289840272], [], [(16, 0), (20, 1)]⟩
def bank154 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds3[20]'(by decide)]
theorem checked154 : row154.checked bank154 = true := by decide +kernel

def row155 : ShortRow := ⟨35577676311, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank155 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked155 : row155.checked bank155 = true := by decide +kernel

def row156 : ShortRow := ⟨35577676319, [0], true, [4994226144001, 7906710340105, 7906720907824, 7908356686528, 7906846736992, 7908325229216], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank156 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked156 : row156.checked bank156 = true := by decide +kernel

def row157 : ShortRow := ⟨35577676343, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank157 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked157 : row157.checked bank157 = true := by decide +kernel

def row158 : ShortRow := ⟨35577676439, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank158 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked158 : row158.checked bank158 = true := by decide +kernel

def row159 : ShortRow := ⟨35577676567, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank159 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked159 : row159.checked bank159 = true := by decide +kernel

def row160 : ShortRow := ⟨35577676575, [0], true, [4994226144001, 7906710340105, 7906720907824, 7908356686528, 7906846736992, 7908325229216], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank160 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked160 : row160.checked bank160 = true := by decide +kernel

def row161 : ShortRow := ⟨35577676599, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank161 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked161 : row161.checked bank161 = true := by decide +kernel

def row162 : ShortRow := ⟨35577676695, [3], true, [7339850892552, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908356687040], [], [(8, 0), (12, 1), (72, 2), (76, 3), (136, 4), (140, 4)]⟩
def bank162 : Array TriangleSevenLiftSeed := #[liftSeeds30[9]'(by decide), liftSeeds1[23]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked162 : row162.checked bank162 = true := by decide +kernel

def row163 : ShortRow := ⟨35577741847, [3], true, [7779405063432, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184], [], [(8, 0), (12, 1), (72, 2), (76, 3)]⟩
def bank163 : Array TriangleSevenLiftSeed := #[liftSeeds17[8]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked163 : row163.checked bank163 = true := by decide +kernel

def row164 : ShortRow := ⟨35577807383, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank164 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked164 : row164.checked bank164 = true := by decide +kernel

def row165 : ShortRow := ⟨35577807391, [0], true, [4994226144001, 7906710340105, 7906720907824, 7908356686528, 7906846736992, 7908325229216], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank165 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked165 : row165.checked bank165 = true := by decide +kernel

def row166 : ShortRow := ⟨35577807415, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (65, 5), (67, 5), (69, 5), (81, 5), (83, 5), (85, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank166 : Array TriangleSevenLiftSeed := #[liftSeeds0[16]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked166 : row166.checked bank166 = true := by decide +kernel

def row167 : ShortRow := ⟨35577807511, [8], true, [4994226144001, 7633042572576, 7779507668288, 7924462814592, 8053311833348, 7906710340618, 7906711077912], [], [(256, 0), (258, 1), (264, 2), (272, 3), (274, 3)]⟩
def bank167 : Array TriangleSevenLiftSeed := #[liftSeeds32[19]'(by decide), liftSeeds32[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked167 : row167.checked bank167 = true := by decide +kernel

def row168 : ShortRow := ⟨35577872919, [3], true, [7779405063432, 7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184], [], [(8, 0), (12, 1), (72, 2), (76, 3)]⟩
def bank168 : Array TriangleSevenLiftSeed := #[liftSeeds17[2]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide)]
theorem checked168 : row168.checked bank168 = true := by decide +kernel

def row169 : ShortRow := ⟨35581346319, [5], true, [7906720907824, 7906846736992, 5854288577282, 7906710340105, 7924462814080, 7906710340618, 8053311832836, 7922248516872], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 0), (160, 0), (161, 1), (162, 2), (163, 1), (164, 0), (165, 1), (168, 0), (172, 3), (288, 4), (289, 1)]⟩
def bank169 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked169 : row169.checked bank169 = true := by decide +kernel

end RamseyC11.CliqueProfiles.SevenBitmap
end
