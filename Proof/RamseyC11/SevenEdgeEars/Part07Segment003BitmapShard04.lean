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

def row255 : ShortRow := ⟨35568771735, [7], true, [7908356687040, 7924462814592, 7906708374033, 7906710340618, 7906720785448, 7906708374546, 7906710340105, 7906711077912, 7906720908336], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 0), (133, 4), (134, 5), (136, 6), (140, 6), (144, 7), (148, 7), (160, 8), (161, 9), (162, 10), (163, 9), (164, 11), (165, 9), (166, 10)]⟩
def bank255 : Array TriangleSevenLiftSeed := #[liftSeeds6[20]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[15]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[14]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide)]
theorem checked255 : row255.checked bank255 = true := by decide +kernel

def row256 : ShortRow := ⟨35568773655, [0, 1, 4, 6, 8], false, [4994226144001, 7906708374546, 7906842559560, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906710340618, 7906846737504, 7924462814592, 7906708374033, 7906711077912, 7906844771408], [519], [(3, 0), (5, 1), (6, 2), (20, 3), (33, 4), (34, 5), (35, 4), (37, 4), (38, 5), (65, 6), (66, 7), (67, 6), (68, 8), (69, 6), (70, 8), (129, 9), (130, 10), (131, 11), (133, 12), (134, 13), (144, 14), (148, 14), (161, 4), (162, 5), (163, 4), (165, 4), (166, 5), (258, 15), (264, 16), (272, 17), (288, 18), (290, 5), (296, 16), (320, 19), (322, 15)]⟩
def bank256 : Array TriangleSevenLiftSeed := #[liftSeeds11[31]'(by decide), liftSeeds14[5]'(by decide), liftSeeds16[7]'(by decide), liftSeeds3[16]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[21]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked256 : row256.checked bank256 = true := by decide +kernel

def row257 : ShortRow := ⟨35568828943, [3, 4, 5, 6, 8], false, [5434019316512, 7906710340105, 7908356686528, 5854288577282, 7906720907824, 7906710340618, 8053311832836, 7906846736992, 7906711077400, 7908254082184, 7924462814080], [519], [(12, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 1), (22, 2), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (65, 8), (66, 9), (67, 9), (68, 10), (69, 10), (70, 9), (72, 11), (76, 10), (80, 12), (81, 13), (82, 9), (83, 9), (84, 10), (85, 10), (86, 9), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 4), (162, 5), (163, 4), (164, 15), (165, 4), (166, 5), (257, 16), (264, 17), (272, 18), (273, 18), (320, 19), (321, 20), (328, 11), (336, 18), (337, 18)]⟩
def bank257 : Array TriangleSevenLiftSeed := #[liftSeeds1[17]'(by decide), liftSeeds2[15]'(by decide), liftSeeds3[1]'(by decide), liftSeeds3[18]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[18]'(by decide), liftSeeds5[1]'(by decide), liftSeeds5[14]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[8]'(by decide), liftSeeds23[27]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[19]'(by decide), liftSeeds9[3]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked257 : row257.checked bank257 = true := by decide +kernel

def row258 : ShortRow := ⟨35568828959, [0, 3, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 7906711077400, 5854288577282, 7908254082184, 5434019316512, 7924462814080], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (40, 9), (44, 8), (65, 10), (67, 10), (69, 10), (72, 11), (76, 12), (81, 10), (83, 10), (85, 10), (129, 13), (130, 14), (131, 15), (132, 16), (133, 17), (134, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (160, 20), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (264, 21), (272, 22), (320, 23), (328, 21), (336, 22)]⟩
def bank258 : Array TriangleSevenLiftSeed := #[liftSeeds12[0]'(by decide), liftSeeds14[6]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[16]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds24[16]'(by decide), liftSeeds7[10]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[19]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[30]'(by decide)]
theorem checked258 : row258.checked bank258 = true := by decide +kernel

def row259 : ShortRow := ⟨35568828975, [1, 3, 5, 7, 8], false, [5434019316512, 7906710340105, 7908356686528, 5854288577282, 7906720907824, 7906710340618, 8053311832836, 7906846736992, 7906711077400, 7193249399553, 7908254082184, 7924462814080], [519], [(3, 0), (6, 1), (12, 2), (18, 3), (19, 3), (22, 3), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (38, 5), (40, 7), (44, 7), (66, 8), (67, 8), (70, 8), (72, 9), (76, 10), (82, 8), (83, 8), (86, 8), (129, 11), (130, 12), (131, 11), (132, 13), (133, 11), (134, 13), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 4), (162, 5), (163, 4), (164, 15), (165, 4), (166, 5), (264, 16), (272, 17), (320, 18), (328, 9), (336, 17)]⟩
def bank259 : Array TriangleSevenLiftSeed := #[liftSeeds12[1]'(by decide), liftSeeds16[8]'(by decide), liftSeeds1[17]'(by decide), liftSeeds3[1]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[18]'(by decide), liftSeeds5[1]'(by decide), liftSeeds5[16]'(by decide), liftSeeds6[0]'(by decide), liftSeeds23[9]'(by decide), liftSeeds24[16]'(by decide), liftSeeds24[27]'(by decide), liftSeeds24[31]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[19]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked259 : row259.checked bank259 = true := by decide +kernel

def row260 : ShortRow := ⟨35568828983, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7193249400066, 7908254082184, 7193352004896, 7924462814592], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (72, 15), (76, 14), (80, 16), (81, 12), (82, 17), (83, 12), (84, 14), (85, 12), (86, 14), (129, 18), (131, 19), (133, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (161, 9), (163, 9), (165, 9), (264, 22), (272, 23), (320, 24), (328, 22), (336, 23)]⟩
def bank260 : Array TriangleSevenLiftSeed := #[liftSeeds12[2]'(by decide), liftSeeds14[7]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[16]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds22[5]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked260 : row260.checked bank260 = true := by decide +kernel

def row261 : ShortRow := ⟨35568829007, [8], true, [5434019316512, 5854288577282, 7924462814080, 8053311832836, 7906710340105, 7906711077400], [], [(256, 0), (257, 1), (264, 2), (272, 3), (273, 3), (320, 4), (321, 5), (328, 6), (336, 3), (337, 3)]⟩
def bank261 : Array TriangleSevenLiftSeed := #[liftSeeds8[28]'(by decide), liftSeeds26[20]'(by decide), liftSeeds9[18]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide), liftSeeds6[0]'(by decide)]
theorem checked261 : row261.checked bank261 = true := by decide +kernel

def row262 : ShortRow := ⟨35568829079, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7906720785448, 7908254082184], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (38, 7), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (131, 16), (133, 17), (145, 18), (147, 18), (149, 18), (160, 19), (161, 6), (162, 7), (163, 6), (164, 8), (165, 6), (166, 7), (258, 20), (264, 21), (272, 22), (274, 22), (288, 23), (290, 7), (320, 24), (322, 20), (328, 21), (336, 22), (338, 22)]⟩
def bank262 : Array TriangleSevenLiftSeed := #[liftSeeds12[3]'(by decide), liftSeeds14[8]'(by decide), liftSeeds1[18]'(by decide), liftSeeds2[16]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[18]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[14]'(by decide), liftSeeds9[8]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked262 : row262.checked bank262 = true := by decide +kernel

def row263 : ShortRow := ⟨35568829199, [0, 3, 5, 6, 8], false, [5434019316512, 7906710340105, 7908356686528, 5854288577282, 7906720907824, 7906710340618, 8053311832836, 7906846736992, 7906711077400, 7908254082184, 7924462814080, 7339850892040], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 3), (33, 5), (34, 6), (35, 5), (36, 7), (37, 5), (38, 6), (40, 8), (44, 8), (65, 9), (66, 10), (67, 10), (68, 11), (69, 11), (70, 10), (72, 12), (76, 11), (80, 13), (81, 14), (82, 10), (83, 10), (84, 11), (85, 11), (86, 10), (129, 15), (131, 15), (133, 15), (145, 16), (147, 16), (149, 16), (160, 17), (161, 5), (162, 6), (163, 5), (164, 17), (165, 5), (166, 6), (257, 18), (272, 19), (273, 19), (320, 20), (321, 21), (336, 19), (337, 19)]⟩
def bank263 : Array TriangleSevenLiftSeed := #[liftSeeds12[4]'(by decide), liftSeeds14[9]'(by decide), liftSeeds1[17]'(by decide), liftSeeds2[15]'(by decide), liftSeeds3[1]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[18]'(by decide), liftSeeds5[1]'(by decide), liftSeeds5[14]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[0]'(by decide), liftSeeds6[8]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[16]'(by decide), liftSeeds8[11]'(by decide), liftSeeds8[19]'(by decide), liftSeeds9[3]'(by decide), liftSeeds33[1]'(by decide), liftSeeds9[30]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked263 : row263.checked bank263 = true := by decide +kernel

def row264 : ShortRow := ⟨35568829207, [3, 4, 5, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7906711077912, 7924462814592, 7908254082184, 7339850892552], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (33, 7), (34, 8), (35, 7), (36, 9), (37, 7), (38, 8), (40, 10), (44, 9), (72, 11), (76, 12), (80, 13), (81, 14), (82, 15), (83, 14), (84, 12), (85, 14), (86, 12), (129, 16), (130, 17), (131, 18), (132, 19), (133, 20), (134, 21), (144, 22), (145, 22), (146, 22), (147, 22), (148, 22), (149, 22), (150, 22), (160, 23), (161, 7), (162, 8), (163, 7), (164, 9), (165, 7), (166, 8), (258, 24), (272, 25), (274, 25), (288, 26), (290, 8), (320, 27), (322, 24), (336, 25), (338, 25)]⟩
def bank264 : Array TriangleSevenLiftSeed := #[liftSeeds1[18]'(by decide), liftSeeds2[16]'(by decide), liftSeeds19[16]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[19]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds4[31]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[4]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[0]'(by decide), liftSeeds7[12]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[15]'(by decide), liftSeeds9[8]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[26]'(by decide)]
theorem checked264 : row264.checked bank264 = true := by decide +kernel

def row265 : ShortRow := ⟨35586064927, [0], true, [4994226144001, 7905068663361, 7905070629409, 7906710340105], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank265 : Array TriangleSevenLiftSeed := #[liftSeeds0[17]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked265 : row265.checked bank265 = true := by decide +kernel

def row266 : ShortRow := ⟨35586130455, [3], true, [7906679620648, 7906710340105, 7906710340618, 7906711077912, 7908254082184, 8053311833348], [], [(8, 0), (12, 1), (72, 2), (76, 3), (264, 4), (328, 4)]⟩
def bank266 : Array TriangleSevenLiftSeed := #[liftSeeds17[9]'(by decide), liftSeeds1[18]'(by decide), liftSeeds0[5]'(by decide), liftSeeds23[8]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked266 : row266.checked bank266 = true := by decide +kernel

def row267 : ShortRow := ⟨35589734927, [4], true, [7906711077400, 7906720907824, 7922821137168, 7905068663361, 7905068663874, 7908356686528], [519], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 0), (21, 1), (22, 2), (80, 0), (84, 3), (144, 4), (145, 4), (146, 4), (147, 4), (148, 4), (149, 4), (150, 4)]⟩
def bank267 : Array TriangleSevenLiftSeed := #[liftSeeds2[3]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds23[9]'(by decide), liftSeeds8[11]'(by decide)]
theorem checked267 : row267.checked bank267 = true := by decide +kernel

def row268 : ShortRow := ⟨35589734935, [4], true, [7906711077912, 7906720908336, 7922821137680, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 0), (84, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8)]⟩
def bank268 : Array TriangleSevenLiftSeed := #[liftSeeds2[4]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked268 : row268.checked bank268 = true := by decide +kernel

def row269 : ShortRow := ⟨35589734943, [4], true, [7906711077400, 7906720907824, 7922821137168, 7905068663361, 7905068663874, 7908356686528], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 0), (84, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8)]⟩
def bank269 : Array TriangleSevenLiftSeed := #[liftSeeds2[3]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked269 : row269.checked bank269 = true := by decide +kernel

def row270 : ShortRow := ⟨35589734959, [4], true, [7906711077400, 7906720907824, 7922821137168, 7905068663361, 7905068663874, 7908356686528], [519], [(16, 0), (17, 1), (18, 2), (19, 2), (20, 0), (21, 1), (22, 2), (80, 0), (84, 3), (144, 4), (145, 4), (146, 4), (147, 4), (148, 4), (149, 4), (150, 4)]⟩
def bank270 : Array TriangleSevenLiftSeed := #[liftSeeds2[3]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds23[9]'(by decide), liftSeeds8[11]'(by decide)]
theorem checked270 : row270.checked bank270 = true := by decide +kernel

def row271 : ShortRow := ⟨35589734967, [4], true, [7906711077912, 7906720908336, 7922821137680, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (84, 8), (144, 9), (145, 9), (146, 9), (147, 9), (148, 9), (149, 9), (150, 9)]⟩
def bank271 : Array TriangleSevenLiftSeed := #[liftSeeds2[4]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[2]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked271 : row271.checked bank271 = true := by decide +kernel

def row272 : ShortRow := ⟨35589800471, [4], true, [7906711077912, 7906720908336, 7922821137680, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 0), (84, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8)]⟩
def bank272 : Array TriangleSevenLiftSeed := #[liftSeeds2[4]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked272 : row272.checked bank272 = true := by decide +kernel

def row273 : ShortRow := ⟨35591832087, [0], true, [4994226144001, 7905068663361, 7906710340105, 7906720908336], [519, 643], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 2), (21, 3), (33, 4), (35, 4), (37, 4), (129, 0), (133, 5), (145, 6), (149, 6), (161, 4), (165, 4)]⟩
def bank273 : Array TriangleSevenLiftSeed := #[liftSeeds10[14]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked273 : row273.checked bank273 = true := by decide +kernel

def row274 : ShortRow := ⟨35591832119, [0], true, [4994226144001, 7905068663361, 7906710340105, 7906720908336], [519, 643], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (129, 7), (133, 8), (145, 9), (149, 9), (161, 6), (165, 6)]⟩
def bank274 : Array TriangleSevenLiftSeed := #[liftSeeds10[14]'(by decide), liftSeeds33[6]'(by decide), liftSeeds33[7]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds6[26]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked274 : row274.checked bank274 = true := by decide +kernel

def row275 : ShortRow := ⟨35593929239, [0, 3, 4, 6, 8], false, [4994226144001, 7905068663874, 7906711077912, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906710340618, 7906846737504, 7924462814592, 7905068663361, 7779507668288, 7922821137680], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 8), (68, 9), (72, 10), (76, 9), (80, 11), (84, 9), (129, 12), (131, 13), (133, 14), (136, 15), (140, 15), (144, 16), (145, 16), (146, 16), (147, 16), (148, 16), (149, 16), (150, 16), (161, 7), (163, 7), (165, 7), (168, 15), (172, 15), (258, 17), (264, 18), (288, 19), (290, 20), (296, 18)]⟩
def bank275 : Array TriangleSevenLiftSeed := #[liftSeeds12[22]'(by decide), liftSeeds14[30]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds7[4]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[12]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked275 : row275.checked bank275 = true := by decide +kernel

def row276 : ShortRow := ⟨35593929247, [0, 1, 4, 6, 8], false, [4994226144001, 7905068663874, 7906711077400, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906710340618, 7906846736992, 7924462814080, 7905068663361, 5854288577282, 7779507667776, 7922821137168], [519], [(3, 0), (5, 1), (6, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (34, 8), (35, 7), (37, 7), (38, 8), (68, 9), (72, 10), (76, 9), (80, 11), (84, 9), (129, 12), (130, 13), (131, 14), (133, 15), (134, 16), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (161, 7), (162, 8), (163, 7), (165, 7), (166, 8), (264, 18), (288, 19), (296, 18)]⟩
def bank276 : Array TriangleSevenLiftSeed := #[liftSeeds12[12]'(by decide), liftSeeds14[19]'(by decide), liftSeeds16[13]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[25]'(by decide), liftSeeds7[10]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked276 : row276.checked bank276 = true := by decide +kernel

def row277 : ShortRow := ⟨35593929271, [0, 3, 4, 6, 8], false, [4994226144001, 7905068663874, 7906711077912, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906710340618, 7906846737504, 7924462814592, 7905068663361, 7193249400066, 7779507668288, 7922821137680], [519, 652], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (40, 8), (44, 8), (68, 9), (72, 10), (76, 9), (80, 11), (84, 9), (129, 12), (131, 13), (133, 14), (136, 15), (144, 16), (145, 16), (146, 16), (147, 16), (148, 16), (149, 16), (150, 16), (161, 7), (163, 7), (165, 7), (168, 15), (264, 17), (288, 18), (296, 17)]⟩
def bank277 : Array TriangleSevenLiftSeed := #[liftSeeds12[13]'(by decide), liftSeeds14[20]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[4]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked277 : row277.checked bank277 = true := by decide +kernel

def row278 : ShortRow := ⟨35593929495, [4], true, [7906711077912, 7906720908336, 7922821137680, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank278 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked278 : row278.checked bank278 = true := by decide +kernel

def row279 : ShortRow := ⟨35593929503, [4], true, [7906711077400, 7906720907824, 7922821137168, 7905068663361, 7905068663874, 7908356686528], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank279 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked279 : row279.checked bank279 = true := by decide +kernel

def row280 : ShortRow := ⟨35593929527, [4], true, [7906711077912, 7906720908336, 7922821137680, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank280 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked280 : row280.checked bank280 = true := by decide +kernel

def row281 : ShortRow := ⟨35593931279, [8], true, [5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 1), (288, 2), (289, 3), (296, 2)]⟩
def bank281 : Array TriangleSevenLiftSeed := #[liftSeeds8[30]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked281 : row281.checked bank281 = true := by decide +kernel

def row282 : ShortRow := ⟨35593931287, [8], true, [4994226144001, 7779507668288, 7922821137680, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank282 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked282 : row282.checked bank282 = true := by decide +kernel

def row283 : ShortRow := ⟨35593931295, [8], true, [4994226144001, 5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank283 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked283 : row283.checked bank283 = true := by decide +kernel

def row284 : ShortRow := ⟨35593931311, [8], true, [5287428391696, 5854288577282, 7193249399553, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank284 : Array TriangleSevenLiftSeed := #[liftSeeds8[30]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked284 : row284.checked bank284 = true := by decide +kernel

def row285 : ShortRow := ⟨35593931319, [8], true, [4994226144001, 7193249400066, 7779507668288, 7922821137680, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank285 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked285 : row285.checked bank285 = true := by decide +kernel

def row286 : ShortRow := ⟨35593932311, [8], true, [4994226144001, 7922756010768, 7923955319616, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank286 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked286 : row286.checked bank286 = true := by decide +kernel

def row287 : ShortRow := ⟨35593932319, [8], true, [4994226144001, 5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank287 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked287 : row287.checked bank287 = true := by decide +kernel

def row288 : ShortRow := ⟨35593932343, [8], true, [4994226144001, 7193249400066, 7922756010768, 7923955319616, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank288 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked288 : row288.checked bank288 = true := by decide +kernel

def row289 : ShortRow := ⟨35593933335, [4], true, [7486451647760, 7906711077912, 7906720908336, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank289 : Array TriangleSevenLiftSeed := #[liftSeeds18[18]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked289 : row289.checked bank289 = true := by decide +kernel

def row290 : ShortRow := ⟨35593933343, [4], true, [7486451647248, 7906711077400, 7906720907824, 7905068663361, 7905068663874, 7908356686528], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank290 : Array TriangleSevenLiftSeed := #[liftSeeds18[18]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked290 : row290.checked bank290 = true := by decide +kernel

def row291 : ShortRow := ⟨35593933367, [4], true, [7486451647760, 7906711077912, 7906720908336, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank291 : Array TriangleSevenLiftSeed := #[liftSeeds18[18]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked291 : row291.checked bank291 = true := by decide +kernel

def row292 : ShortRow := ⟨35593933591, [4], true, [7486451647760, 7906711077912, 7906720908336, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank292 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked292 : row292.checked bank292 = true := by decide +kernel

def row293 : ShortRow := ⟨35593933599, [4], true, [7486451647248, 7906711077400, 7906720907824, 7905068663361, 7905068663874, 7908356686528], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank293 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked293 : row293.checked bank293 = true := by decide +kernel

def row294 : ShortRow := ⟨35593933623, [4], true, [7486451647760, 7906711077912, 7906720908336, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (150, 7)]⟩
def bank294 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked294 : row294.checked bank294 = true := by decide +kernel

def row295 : ShortRow := ⟨35593935375, [8], true, [5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank295 : Array TriangleSevenLiftSeed := #[liftSeeds8[30]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked295 : row295.checked bank295 = true := by decide +kernel

def row296 : ShortRow := ⟨35593935383, [8], true, [4994226144001, 7486451647760, 7779507668288, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank296 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked296 : row296.checked bank296 = true := by decide +kernel

def row297 : ShortRow := ⟨35593935391, [8], true, [4994226144001, 5287428391696, 5854288577282, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank297 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked297 : row297.checked bank297 = true := by decide +kernel

def row298 : ShortRow := ⟨35593935407, [8], true, [5287428391696, 5854288577282, 7193249399553, 7779507667776, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank298 : Array TriangleSevenLiftSeed := #[liftSeeds8[30]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked298 : row298.checked bank298 = true := by decide +kernel

def row299 : ShortRow := ⟨35593935415, [8], true, [4994226144001, 7193249400066, 7486451647760, 7779507668288, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank299 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked299 : row299.checked bank299 = true := by decide +kernel

def row300 : ShortRow := ⟨35593994775, [0], true, [5414495404801, 7905068663361, 7906710340105, 7906720908336], [519], [(1, 0), (3, 0), (5, 0), (17, 1), (19, 1), (21, 1), (33, 2), (35, 2), (37, 2), (129, 3), (131, 4), (133, 5), (145, 6), (147, 6), (149, 6), (161, 2), (163, 2), (165, 2)]⟩
def bank300 : Array TriangleSevenLiftSeed := #[liftSeeds10[15]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[0]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked300 : row300.checked bank300 = true := by decide +kernel

def row301 : ShortRow := ⟨35594060311, [0], true, [7613518660353, 7905068663361, 7906710340105, 7906720908336], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (129, 5), (131, 6), (133, 7), (145, 8), (147, 8), (149, 8), (161, 4), (163, 4), (165, 4)]⟩
def bank301 : Array TriangleSevenLiftSeed := #[liftSeeds10[16]'(by decide), liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked301 : row301.checked bank301 = true := by decide +kernel

def row302 : ShortRow := ⟨35594060319, [0], true, [7613518660353, 7905068663361, 7906710340105, 7906720907824], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (129, 5), (131, 6), (133, 7), (145, 8), (147, 8), (149, 8), (161, 4), (163, 4), (165, 4)]⟩
def bank302 : Array TriangleSevenLiftSeed := #[liftSeeds10[16]'(by decide), liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked302 : row302.checked bank302 = true := by decide +kernel

def row303 : ShortRow := ⟨35594060343, [0], true, [7613518660353, 7905068663361, 7906710340105, 7906720908336], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 3), (21, 3), (33, 4), (35, 4), (37, 4), (129, 5), (131, 6), (133, 7), (145, 8), (147, 8), (149, 8), (161, 4), (163, 4), (165, 4)]⟩
def bank303 : Array TriangleSevenLiftSeed := #[liftSeeds10[16]'(by decide), liftSeeds12[19]'(by decide), liftSeeds14[26]'(by decide), liftSeeds2[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked303 : row303.checked bank303 = true := by decide +kernel

def row304 : ShortRow := ⟨35598123535, [1], true, [5854288577282, 7905068663874, 7906710340618, 7906720907824], [519, 646], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 1), (22, 1), (34, 2), (35, 3), (38, 2), (130, 0), (131, 0), (146, 4), (147, 4), (162, 2), (163, 3)]⟩
def bank304 : Array TriangleSevenLiftSeed := #[liftSeeds11[3]'(by decide), liftSeeds3[5]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds8[11]'(by decide)]
theorem checked304 : row304.checked bank304 = true := by decide +kernel

def row305 : ShortRow := ⟨35598123543, [4], true, [7906711077912, 7906720908336, 7922821137680, 7905068663361, 7905068663874, 7908356687040], [519, 646], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (84, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7)]⟩
def bank305 : Array TriangleSevenLiftSeed := #[liftSeeds2[1]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked305 : row305.checked bank305 = true := by decide +kernel

def row306 : ShortRow := ⟨35598123551, [1], true, [5854288577282, 7905068663874, 7906710340618, 7906720907824], [519, 646], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 2), (22, 3), (34, 4), (35, 5), (38, 4), (130, 0), (131, 6), (146, 7), (147, 7), (162, 4), (163, 5)]⟩
def bank306 : Array TriangleSevenLiftSeed := #[liftSeeds11[3]'(by decide), liftSeeds3[5]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[30]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked306 : row306.checked bank306 = true := by decide +kernel

def row307 : ShortRow := ⟨35598123567, [1], true, [5854288577282, 7905068663874, 7906710340618, 7906720907824], [519, 646], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 1), (22, 1), (34, 2), (35, 3), (38, 2), (130, 0), (131, 0), (146, 4), (147, 4), (162, 2), (163, 3)]⟩
def bank307 : Array TriangleSevenLiftSeed := #[liftSeeds11[3]'(by decide), liftSeeds3[5]'(by decide), liftSeeds4[13]'(by decide), liftSeeds21[27]'(by decide), liftSeeds8[11]'(by decide)]
theorem checked307 : row307.checked bank307 = true := by decide +kernel

def row308 : ShortRow := ⟨35602317879, [3, 4, 5, 6, 8], false, [4994226144001, 7905641530440, 7906720908336, 7193249400066, 7908356687040, 7906710340105, 8053311833348, 7906710340618, 7906846737504, 7906711077912, 7924462814592, 7923393266976], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (33, 7), (34, 8), (35, 7), (36, 9), (37, 7), (38, 8), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (80, 15), (81, 12), (82, 16), (83, 12), (84, 14), (85, 12), (86, 14), (136, 17), (140, 17), (144, 18), (145, 18), (146, 18), (147, 18), (148, 18), (149, 18), (150, 18), (160, 19), (161, 7), (162, 8), (163, 7), (164, 19), (165, 7), (166, 8), (168, 17), (172, 17), (264, 20), (272, 21), (320, 22), (336, 21)]⟩
def bank308 : Array TriangleSevenLiftSeed := #[liftSeeds1[25]'(by decide), liftSeeds2[11]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[24]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[25]'(by decide), liftSeeds5[5]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[17]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[2]'(by decide), liftSeeds6[16]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked308 : row308.checked bank308 = true := by decide +kernel

def row309 : ShortRow := ⟨35602317975, [0, 2, 3, 5, 7], false, [4994226144001, 7905641530440, 7906720908336, 7906710340618, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7924462814592, 7906711077912, 7906720785448, 7923393266976], [519], [(3, 0), (5, 1), (6, 2), (12, 3), (17, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (34, 10), (35, 9), (36, 11), (37, 9), (38, 10), (65, 12), (67, 12), (68, 13), (69, 12), (70, 13), (81, 12), (83, 12), (84, 13), (85, 12), (86, 13), (129, 14), (130, 15), (131, 16), (132, 17), (133, 18), (134, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (160, 22), (161, 9), (162, 10), (163, 9), (164, 11), (165, 9), (166, 10), (264, 23)]⟩
def bank309 : Array TriangleSevenLiftSeed := #[liftSeeds12[23]'(by decide), liftSeeds15[0]'(by decide), liftSeeds16[16]'(by decide), liftSeeds1[13]'(by decide), liftSeeds2[23]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[24]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[19]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[26]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[14]'(by decide), liftSeeds33[19]'(by decide)]
theorem checked309 : row309.checked bank309 = true := by decide +kernel

def row310 : ShortRow := ⟨35602579991, [0, 3, 5, 7, 8], false, [5011338904321, 7905641530440, 7906643493922, 7908289840272, 8053311833348, 7906643493409, 7906710340618, 7908356687040, 7906720908336, 7906710340105, 7923393266976, 7906711077912, 7924462814592, 7906846737504], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (36, 6), (40, 7), (44, 8), (65, 9), (67, 9), (69, 9), (81, 9), (83, 9), (85, 9), (129, 10), (130, 11), (131, 12), (132, 13), (133, 14), (134, 15), (136, 16), (140, 16), (160, 17), (164, 6), (168, 16), (172, 16), (258, 18), (264, 19), (272, 20), (274, 20), (320, 21), (322, 21), (336, 20), (338, 20)]⟩
def bank310 : Array TriangleSevenLiftSeed := #[liftSeeds12[24]'(by decide), liftSeeds15[1]'(by decide), liftSeeds1[25]'(by decide), liftSeeds2[23]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds4[25]'(by decide), liftSeeds5[5]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[5]'(by decide), liftSeeds7[19]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[30]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds8[22]'(by decide), liftSeeds9[14]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds10[3]'(by decide)]
theorem checked310 : row310.checked bank310 = true := by decide +kernel

def row311 : ShortRow := ⟨35602842135, [0], true, [4994226144001, 7906710340105, 7906720908336, 7908356687040, 7906846737504, 7908325229728], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (85, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11)]⟩
def bank311 : Array TriangleSevenLiftSeed := #[liftSeeds0[18]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked311 : row311.checked bank311 = true := by decide +kernel

def row312 : ShortRow := ⟨35602842143, [0], true, [4994226144001, 7906710340105, 7906720907824, 7908356686528, 7906846736992, 7908325229216], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (81, 7), (83, 7), (85, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11)]⟩
def bank312 : Array TriangleSevenLiftSeed := #[liftSeeds0[18]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[19]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked312 : row312.checked bank312 = true := by decide +kernel

def row313 : ShortRow := ⟨35603104279, [7], true, [7908289840272, 7908325229728, 7908356687040, 7924462814592, 7906710340105, 7906710340618], [519], [(128, 0), (129, 1), (130, 2), (131, 3), (132, 4), (133, 5), (134, 6), (136, 7), (140, 7)]⟩
def bank313 : Array TriangleSevenLiftSeed := #[liftSeeds24[3]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[18]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[31]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked313 : row313.checked bank313 = true := by decide +kernel

def row314 : ShortRow := ⟨35603104287, [8], true, [5011338904321, 5854288577282, 7923393266464, 7924462814080, 8053311832836, 7905641529928, 7906711077400], [], [(256, 0), (264, 1), (272, 2), (320, 3), (336, 2)]⟩
def bank314 : Array TriangleSevenLiftSeed := #[liftSeeds32[20]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds10[3]'(by decide)]
theorem checked314 : row314.checked bank314 = true := by decide +kernel

def row315 : ShortRow := ⟨35610706455, [0, 1, 4, 6, 8], false, [4994226144001, 7905641530440, 7906720908336, 7906710340618, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7924462814592, 7906711077912, 7779507668288, 7923393266976], [519], [(3, 0), (5, 1), (6, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (34, 8), (35, 7), (37, 7), (38, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (80, 12), (81, 9), (82, 13), (83, 9), (84, 11), (85, 9), (86, 11), (129, 14), (130, 15), (131, 16), (133, 17), (134, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 7), (162, 8), (163, 7), (165, 7), (166, 8), (258, 20), (264, 21), (272, 22), (274, 22)]⟩
def bank315 : Array TriangleSevenLiftSeed := #[liftSeeds12[25]'(by decide), liftSeeds15[2]'(by decide), liftSeeds16[17]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[4]'(by decide), liftSeeds3[24]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[5]'(by decide), liftSeeds7[19]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[12]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked315 : row315.checked bank315 = true := by decide +kernel

def row316 : ShortRow := ⟨35610706463, [5], true, [7906720907824, 7906846736992, 7923393266464, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (168, 6), (172, 6)]⟩
def bank316 : Array TriangleSevenLiftSeed := #[liftSeeds20[22]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[25]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked316 : row316.checked bank316 = true := by decide +kernel

def row317 : ShortRow := ⟨35610706487, [5], true, [7906720908336, 7906846737504, 7923393266976, 7906710340105, 7906710340618], [519], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (166, 2), (168, 6), (172, 6)]⟩
def bank317 : Array TriangleSevenLiftSeed := #[liftSeeds20[23]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[25]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked317 : row317.checked bank317 = true := by decide +kernel

def row318 : ShortRow := ⟨35610706583, [0, 3, 4, 6, 8], false, [4994226144001, 7905641530440, 7906720908336, 7906710340618, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7924462814592, 7906711077912, 7906720785448, 7779507668288, 7923393266976], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 3), (20, 5), (21, 3), (22, 6), (33, 7), (35, 7), (37, 7), (65, 8), (66, 9), (67, 8), (68, 10), (69, 8), (70, 10), (80, 11), (81, 8), (82, 12), (83, 8), (84, 10), (85, 8), (86, 10), (129, 13), (131, 14), (133, 15), (136, 16), (140, 16), (144, 17), (145, 17), (146, 17), (147, 17), (148, 17), (149, 17), (150, 17), (161, 7), (163, 7), (165, 7), (258, 18), (264, 19), (272, 20), (274, 20)]⟩
def bank318 : Array TriangleSevenLiftSeed := #[liftSeeds12[14]'(by decide), liftSeeds14[21]'(by decide), liftSeeds1[23]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[4]'(by decide), liftSeeds3[24]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[23]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[11]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[4]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked318 : row318.checked bank318 = true := by decide +kernel

def row319 : ShortRow := ⟨35619095063, [4], true, [7906711077912, 7906720908336, 7922821137680, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 0), (84, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8)]⟩
def bank319 : Array TriangleSevenLiftSeed := #[liftSeeds2[5]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked319 : row319.checked bank319 = true := by decide +kernel

def row320 : ShortRow := ⟨35619095071, [4], true, [7906711077400, 7906720907824, 7922821137168, 7905068663361, 7905068663874, 7908356686528], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 0), (84, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8)]⟩
def bank320 : Array TriangleSevenLiftSeed := #[liftSeeds18[27]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked320 : row320.checked bank320 = true := by decide +kernel

def row321 : ShortRow := ⟨35635872279, [0, 3, 4, 6, 8], false, [4994226144001, 7906217591888, 7906710340618, 7906720908336, 7906846737504, 7924462814592, 7906710340105, 8053311833348, 7908356687040, 7906711077912, 7923959498048], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (72, 15), (76, 14), (129, 16), (131, 17), (133, 18), (136, 19), (140, 19), (144, 20), (145, 20), (146, 20), (147, 20), (148, 20), (149, 20), (150, 20), (161, 9), (163, 9), (165, 9), (168, 19), (172, 19), (258, 21), (264, 22), (272, 23), (274, 23), (288, 24), (290, 25), (296, 22)]⟩
def bank321 : Array TriangleSevenLiftSeed := #[liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds1[26]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[7]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[25]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[6]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[25]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds7[6]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[15]'(by decide), liftSeeds33[19]'(by decide), liftSeeds32[30]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked321 : row321.checked bank321 = true := by decide +kernel

def row322 : ShortRow := ⟨35635872287, [0], true, [4994226144001, 7906710340105, 7906217591376, 7906720907824, 7906846736992, 7908356686528], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank322 : Array TriangleSevenLiftSeed := #[liftSeeds0[19]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds7[6]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked322 : row322.checked bank322 = true := by decide +kernel

def row323 : ShortRow := ⟨35635872311, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank323 : Array TriangleSevenLiftSeed := #[liftSeeds0[20]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[26]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked323 : row323.checked bank323 = true := by decide +kernel

def row324 : ShortRow := ⟨35635872407, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank324 : Array TriangleSevenLiftSeed := #[liftSeeds0[21]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[24]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[27]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked324 : row324.checked bank324 = true := by decide +kernel

def row325 : ShortRow := ⟨35635874319, [8], true, [5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank325 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked325 : row325.checked bank325 = true := by decide +kernel

def row326 : ShortRow := ⟨35635874327, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank326 : Array TriangleSevenLiftSeed := #[liftSeeds0[22]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked326 : row326.checked bank326 = true := by decide +kernel

def row327 : ShortRow := ⟨35635874335, [8], true, [4994226144001, 5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank327 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked327 : row327.checked bank327 = true := by decide +kernel

def row328 : ShortRow := ⟨35635874351, [8], true, [5287428391696, 5854288577282, 7193249399553, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank328 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked328 : row328.checked bank328 = true := by decide +kernel

def row329 : ShortRow := ⟨35635874359, [8], true, [4994226144001, 7193249400066, 7195463697680, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank329 : Array TriangleSevenLiftSeed := #[liftSeeds25[26]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked329 : row329.checked bank329 = true := by decide +kernel

def row330 : ShortRow := ⟨35635874455, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank330 : Array TriangleSevenLiftSeed := #[liftSeeds0[22]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[13]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[29]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked330 : row330.checked bank330 = true := by decide +kernel

def row331 : ShortRow := ⟨35635875351, [8], true, [4994226144001, 4996440441616, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank331 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked331 : row331.checked bank331 = true := by decide +kernel

def row332 : ShortRow := ⟨35635875359, [8], true, [4994226144001, 5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank332 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked332 : row332.checked bank332 = true := by decide +kernel

def row333 : ShortRow := ⟨35635875383, [8], true, [4994226144001, 4996440441616, 7193249400066, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank333 : Array TriangleSevenLiftSeed := #[liftSeeds25[27]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked333 : row333.checked bank333 = true := by decide +kernel

def row334 : ShortRow := ⟨35635876375, [0, 3, 4, 6, 8], false, [4994226144001, 7906217591888, 7906710340618, 7906720908336, 7906846737504, 7924462814592, 7906710340105, 8053311833348, 7908356687040, 7906711077912, 7923959498048, 7486451647760], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (72, 15), (76, 14), (129, 16), (131, 17), (133, 18), (136, 19), (140, 19), (144, 20), (145, 20), (146, 20), (147, 20), (148, 20), (149, 20), (150, 20), (161, 9), (163, 9), (165, 9), (168, 19), (172, 19), (258, 21), (264, 22), (288, 23), (290, 24), (296, 22)]⟩
def bank334 : Array TriangleSevenLiftSeed := #[liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[25]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[6]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked334 : row334.checked bank334 = true := by decide +kernel

def row335 : ShortRow := ⟨35635876383, [0], true, [4994226144001, 7906710340105, 7906217591376, 7906720907824, 7906846736992, 7908356686528], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank335 : Array TriangleSevenLiftSeed := #[liftSeeds0[19]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked335 : row335.checked bank335 = true := by decide +kernel

def row336 : ShortRow := ⟨35635876407, [0], true, [4994226144001, 7906710340105, 7906217591888, 7906720908336, 7906846737504, 7908356687040], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (65, 7), (67, 7), (69, 7), (129, 8), (131, 9), (133, 10), (145, 11), (147, 11), (149, 11), (161, 6), (163, 6), (165, 6)]⟩
def bank336 : Array TriangleSevenLiftSeed := #[liftSeeds0[20]'(by decide), liftSeeds1[3]'(by decide), liftSeeds1[6]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked336 : row336.checked bank336 = true := by decide +kernel

def row337 : ShortRow := ⟨35635876503, [8], true, [4994226144001, 7486451524872, 7486451647760, 7923959498048, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (288, 2), (290, 3)]⟩
def bank337 : Array TriangleSevenLiftSeed := #[liftSeeds25[28]'(by decide), liftSeeds9[7]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked337 : row337.checked bank337 = true := by decide +kernel

def row338 : ShortRow := ⟨35635878415, [8], true, [5287428391696, 5854288577282, 7923959497536, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 0), (288, 1), (289, 2), (296, 1)]⟩
def bank338 : Array TriangleSevenLiftSeed := #[liftSeeds9[0]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked338 : row338.checked bank338 = true := by decide +kernel

def row339 : ShortRow := ⟨35635878423, [8], true, [4994226144001, 7486451647760, 7923959498048, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank339 : Array TriangleSevenLiftSeed := #[liftSeeds25[29]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked339 : row339.checked bank339 = true := by decide +kernel

end RamseyC11.CliqueProfiles.SevenBitmap
end
