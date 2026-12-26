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

def row170 : ShortRow := ⟨35581346327, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7779507668288, 7924462814592], [519, 646], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 0), (21, 1), (22, 2), (80, 3), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (272, 8), (274, 8)]⟩
def bank170 : Array TriangleSevenLiftSeed := #[liftSeeds2[1]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked170 : row170.checked bank170 = true := by decide +kernel

def row171 : ShortRow := ⟨35581346335, [5], true, [7906720907824, 7906846736992, 4994226144001, 7906710340618, 7924462814080, 7906710340105, 8053311832836, 5854288577282, 7922248516872], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (168, 5), (172, 5), (288, 6)]⟩
def bank171 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked171 : row171.checked bank171 = true := by decide +kernel

def row172 : ShortRow := ⟨35581346351, [5], true, [7906720907824, 7906846736992, 5854288577282, 7906710340105, 7924462814080, 7906710340618, 8053311832836, 7193249399553, 7922248516872], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (168, 4), (172, 4), (288, 5)]⟩
def bank172 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds32[17]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked172 : row172.checked bank172 = true := by decide +kernel

def row173 : ShortRow := ⟨35581346359, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 7193249400066, 8053311833348, 7779507668288, 7924462814592], [519, 646], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 0), (21, 1), (22, 3), (80, 4), (81, 5), (82, 6), (83, 5), (84, 7), (85, 5), (86, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (272, 9)]⟩
def bank173 : Array TriangleSevenLiftSeed := #[liftSeeds2[1]'(by decide), liftSeeds2[21]'(by decide), liftSeeds2[30]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked173 : row173.checked bank173 = true := by decide +kernel

def row174 : ShortRow := ⟨35581346455, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7779507668288, 7924462814592], [519, 646], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 0), (21, 1), (22, 2), (80, 3), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (272, 8), (274, 8)]⟩
def bank174 : Array TriangleSevenLiftSeed := #[liftSeeds2[1]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked174 : row174.checked bank174 = true := by decide +kernel

def row175 : ShortRow := ⟨35581346583, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7924462814592, 7906710340105, 8053311833348, 7339850892552], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (168, 5), (172, 5), (288, 6), (290, 2)]⟩
def bank175 : Array TriangleSevenLiftSeed := #[liftSeeds20[20]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked175 : row175.checked bank175 = true := by decide +kernel

def row176 : ShortRow := ⟨35581346615, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7924462814592, 7906710340105, 8053311833348, 7193249400066, 7339850892552], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (168, 5), (172, 5), (288, 6)]⟩
def bank176 : Array TriangleSevenLiftSeed := #[liftSeeds20[9]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked176 : row176.checked bank176 = true := by decide +kernel

def row177 : ShortRow := ⟨35581348375, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7779507668288, 7924462814592], [519, 646], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 2), (21, 1), (22, 3), (80, 4), (81, 5), (82, 6), (83, 5), (84, 7), (85, 5), (86, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (272, 9), (274, 9)]⟩
def bank177 : Array TriangleSevenLiftSeed := #[liftSeeds2[1]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked177 : row177.checked bank177 = true := by decide +kernel

def row178 : ShortRow := ⟨35581379087, [5], true, [7906720907824, 7906846736992, 5580381807368, 5854288577282, 7906710340105, 7906710340618, 7924462814080, 7908254081672, 8053311832836], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (288, 4), (289, 1)]⟩
def bank178 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked178 : row178.checked bank178 = true := by decide +kernel

def row179 : ShortRow := ⟨35581379095, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1)]⟩
def bank179 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked179 : row179.checked bank179 = true := by decide +kernel

def row180 : ShortRow := ⟨35581379103, [5], true, [4994328748832, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1)]⟩
def bank180 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds3[31]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked180 : row180.checked bank180 = true := by decide +kernel

def row181 : ShortRow := ⟨35581379119, [5], true, [7193352004384, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank181 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds33[9]'(by decide), liftSeeds25[15]'(by decide)]
theorem checked181 : row181.checked bank181 = true := by decide +kernel

def row182 : ShortRow := ⟨35581379127, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1)]⟩
def bank182 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked182 : row182.checked bank182 = true := by decide +kernel

def row183 : ShortRow := ⟨35581379351, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1)]⟩
def bank183 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked183 : row183.checked bank183 = true := by decide +kernel

def row184 : ShortRow := ⟨35581379383, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1)]⟩
def bank184 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked184 : row184.checked bank184 = true := by decide +kernel

def row185 : ShortRow := ⟨35581411855, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank185 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[12]'(by decide)]
theorem checked185 : row185.checked bank185 = true := by decide +kernel

def row186 : ShortRow := ⟨35581411863, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 7906710340105, 7924462814592, 7779405063432], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (288, 6), (290, 2)]⟩
def bank186 : Array TriangleSevenLiftSeed := #[liftSeeds20[21]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked186 : row186.checked bank186 = true := by decide +kernel

def row187 : ShortRow := ⟨35581411871, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank187 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked187 : row187.checked bank187 = true := by decide +kernel

def row188 : ShortRow := ⟨35581411887, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254082184], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 3), (44, 3), (160, 3), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank188 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[12]'(by decide)]
theorem checked188 : row188.checked bank188 = true := by decide +kernel

def row189 : ShortRow := ⟨35581411895, [5], true, [7193352004896, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank189 : Array TriangleSevenLiftSeed := #[liftSeeds20[15]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked189 : row189.checked bank189 = true := by decide +kernel

def row190 : ShortRow := ⟨35581412119, [5], true, [7906720908336, 7906846737504, 4994226144001, 7906710340618, 7908254082184, 8053311833348, 7906710340105, 7924462814592, 7339850892552], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (288, 6), (290, 2)]⟩
def bank190 : Array TriangleSevenLiftSeed := #[liftSeeds20[20]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked190 : row190.checked bank190 = true := by decide +kernel

def row191 : ShortRow := ⟨35581412151, [5], true, [7193352004896, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254082184], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank191 : Array TriangleSevenLiftSeed := #[liftSeeds20[9]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked191 : row191.checked bank191 = true := by decide +kernel

def row192 : ShortRow := ⟨35581444623, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 3), (44, 3), (160, 3), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank192 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[12]'(by decide)]
theorem checked192 : row192.checked bank192 = true := by decide +kernel

def row193 : ShortRow := ⟨35581444631, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank193 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked193 : row193.checked bank193 = true := by decide +kernel

def row194 : ShortRow := ⟨35581444639, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank194 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked194 : row194.checked bank194 = true := by decide +kernel

def row195 : ShortRow := ⟨35581444655, [5], true, [5434019316512, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank195 : Array TriangleSevenLiftSeed := #[liftSeeds33[12]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide)]
theorem checked195 : row195.checked bank195 = true := by decide +kernel

def row196 : ShortRow := ⟨35581444663, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank196 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked196 : row196.checked bank196 = true := by decide +kernel

def row197 : ShortRow := ⟨35581444887, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank197 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked197 : row197.checked bank197 = true := by decide +kernel

def row198 : ShortRow := ⟨35581444919, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank198 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[19]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked198 : row198.checked bank198 = true := by decide +kernel

def row199 : ShortRow := ⟨35581477391, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 0), (44, 3), (160, 0), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (168, 4), (172, 4)]⟩
def bank199 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds32[17]'(by decide)]
theorem checked199 : row199.checked bank199 = true := by decide +kernel

def row200 : ShortRow := ⟨35581477399, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7779507668288, 7924462814592], [519, 646], [(16, 0), (17, 1), (18, 2), (19, 1), (20, 3), (21, 1), (22, 4), (80, 5), (81, 6), (82, 7), (83, 6), (84, 8), (85, 6), (86, 8), (144, 9), (145, 9), (146, 9), (147, 9), (148, 9), (149, 9), (272, 10), (274, 10)]⟩
def bank200 : Array TriangleSevenLiftSeed := #[liftSeeds2[1]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[2]'(by decide), liftSeeds3[20]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked200 : row200.checked bank200 = true := by decide +kernel

def row201 : ShortRow := ⟨35581477407, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 4), (160, 5), (161, 1), (162, 2), (163, 1), (164, 5), (165, 1), (168, 6), (172, 6)]⟩
def bank201 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[15]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked201 : row201.checked bank201 = true := by decide +kernel

def row202 : ShortRow := ⟨35581477423, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1), (168, 6), (172, 6)]⟩
def bank202 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds22[15]'(by decide), liftSeeds25[16]'(by decide), liftSeeds32[17]'(by decide)]
theorem checked202 : row202.checked bank202 = true := by decide +kernel

def row203 : ShortRow := ⟨35581477431, [1], true, [7193249400066, 7906710340618, 7906720908336, 7908356687040, 7906846737504], [519, 646], [(2, 0), (3, 1), (6, 0), (18, 2), (19, 3), (22, 4), (34, 5), (35, 6), (38, 5), (66, 7), (67, 8), (70, 9), (82, 10), (83, 8), (86, 9), (130, 11), (131, 12), (146, 13), (147, 13), (162, 5), (163, 6)]⟩
def bank203 : Array TriangleSevenLiftSeed := #[liftSeeds28[20]'(by decide), liftSeeds12[19]'(by decide), liftSeeds2[30]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[30]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds5[17]'(by decide), liftSeeds0[3]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[16]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked203 : row203.checked bank203 = true := by decide +kernel

def row204 : ShortRow := ⟨35581477655, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (168, 5), (172, 5)]⟩
def bank204 : Array TriangleSevenLiftSeed := #[liftSeeds20[20]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked204 : row204.checked bank204 = true := by decide +kernel

def row205 : ShortRow := ⟨35581477687, [5], true, [7633042572576, 7906720908336, 7906846737504, 7906710340105, 7906710340618], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1), (168, 5), (172, 5)]⟩
def bank205 : Array TriangleSevenLiftSeed := #[liftSeeds20[9]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked205 : row205.checked bank205 = true := by decide +kernel

def row206 : ShortRow := ⟨35581479447, [4], true, [7906711077912, 7906720908336, 4994226144001, 7908356687040, 8053311833348, 7779507668288, 7924462814592], [519, 646], [(16, 0), (17, 1), (18, 0), (19, 1), (20, 0), (21, 1), (22, 2), (80, 3), (81, 4), (82, 5), (83, 4), (84, 6), (85, 4), (86, 6), (144, 7), (145, 7), (146, 7), (147, 7), (148, 7), (149, 7), (272, 8), (274, 8)]⟩
def bank206 : Array TriangleSevenLiftSeed := #[liftSeeds1[29]'(by decide), liftSeeds2[21]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[11]'(by decide), liftSeeds0[3]'(by decide), liftSeeds6[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked206 : row206.checked bank206 = true := by decide +kernel

def row207 : ShortRow := ⟨35581510159, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank207 : Array TriangleSevenLiftSeed := #[liftSeeds0[0]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds22[15]'(by decide), liftSeeds25[15]'(by decide)]
theorem checked207 : row207.checked bank207 = true := by decide +kernel

def row208 : ShortRow := ⟨35581510167, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1)]⟩
def bank208 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked208 : row208.checked bank208 = true := by decide +kernel

def row209 : ShortRow := ⟨35581510175, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1)]⟩
def bank209 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked209 : row209.checked bank209 = true := by decide +kernel

def row210 : ShortRow := ⟨35581510191, [5], true, [7633042572064, 7906720907824, 7906846736992, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 3), (37, 1), (38, 2), (40, 4), (44, 3), (160, 5), (161, 1), (162, 2), (163, 1), (164, 3), (165, 1)]⟩
def bank210 : Array TriangleSevenLiftSeed := #[liftSeeds33[9]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds33[15]'(by decide), liftSeeds22[15]'(by decide), liftSeeds25[15]'(by decide)]
theorem checked210 : row210.checked bank210 = true := by decide +kernel

def row211 : ShortRow := ⟨35581510199, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1)]⟩
def bank211 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked211 : row211.checked bank211 = true := by decide +kernel

def row212 : ShortRow := ⟨35581510423, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1)]⟩
def bank212 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked212 : row212.checked bank212 = true := by decide +kernel

def row213 : ShortRow := ⟨35581510455, [5], true, [4994328748832, 7906720908336, 7906846737504, 7906710340105, 7906710340618, 7908254081672], [519, 646], [(32, 0), (33, 1), (34, 2), (35, 1), (36, 0), (37, 1), (38, 2), (40, 3), (44, 3), (160, 4), (161, 1), (162, 2), (163, 1), (164, 4), (165, 1)]⟩
def bank213 : Array TriangleSevenLiftSeed := #[liftSeeds3[31]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide)]
theorem checked213 : row213.checked bank213 = true := by decide +kernel

def row214 : ShortRow := ⟨35581608471, [5], true, [7906643493409, 7906643493922, 7906720908336, 7906846737504, 7923318064416], [], [(32, 0), (36, 0), (40, 1), (44, 1), (160, 2), (164, 2), (168, 3), (172, 3)]⟩
def bank214 : Array TriangleSevenLiftSeed := #[liftSeeds4[0]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked214 : row214.checked bank214 = true := by decide +kernel

def row215 : ShortRow := ⟨35581610519, [3], true, [7906710340105, 7906710340618, 7906711077912, 7906842559560, 7922248516872], [], [(8, 0), (12, 1), (40, 2), (44, 2), (136, 3), (140, 3), (168, 3), (172, 3)]⟩
def bank215 : Array TriangleSevenLiftSeed := #[liftSeeds17[4]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked215 : row215.checked bank215 = true := by decide +kernel

def row216 : ShortRow := ⟨35581739543, [5], true, [7633042572576, 7906643493409, 7906643493922, 7906720908336, 7906846737504], [], [(32, 0), (36, 0), (40, 1), (44, 1), (160, 2), (164, 2), (168, 3), (172, 3)]⟩
def bank216 : Array TriangleSevenLiftSeed := #[liftSeeds4[0]'(by decide), liftSeeds5[4]'(by decide), liftSeeds8[24]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked216 : row216.checked bank216 = true := by decide +kernel

def row217 : ShortRow := ⟨35581741591, [3], true, [7633038394632, 7906710340105, 7906710340618, 7906711077912, 7906842559560], [], [(8, 0), (12, 1), (40, 2), (44, 2), (136, 3), (140, 3), (168, 3), (172, 3)]⟩
def bank217 : Array TriangleSevenLiftSeed := #[liftSeeds17[4]'(by decide), liftSeeds1[23]'(by decide), liftSeeds5[4]'(by decide), liftSeeds32[13]'(by decide)]
theorem checked217 : row217.checked bank217 = true := by decide +kernel

def row218 : ShortRow := ⟨35581870615, [8], true, [4994226144001, 7779476210976, 7779507668288, 7922248516872, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (272, 2), (274, 2)]⟩
def bank218 : Array TriangleSevenLiftSeed := #[liftSeeds25[25]'(by decide), liftSeeds9[11]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked218 : row218.checked bank218 = true := by decide +kernel

def row219 : ShortRow := ⟨35581870743, [8], true, [4994226144001, 7779476210976, 7779507668288, 7922248516872, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (272, 2), (274, 2)]⟩
def bank219 : Array TriangleSevenLiftSeed := #[liftSeeds25[25]'(by decide), liftSeeds9[4]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked219 : row219.checked bank219 = true := by decide +kernel

def row220 : ShortRow := ⟨35582001687, [8], true, [4994226144001, 7633042572576, 7779507668288, 7922248516872, 7924462814592, 8053311833348], [], [(256, 0), (258, 1), (272, 2), (274, 2)]⟩
def bank220 : Array TriangleSevenLiftSeed := #[liftSeeds25[25]'(by decide), liftSeeds32[28]'(by decide), liftSeeds32[30]'(by decide)]
theorem checked220 : row220.checked bank220 = true := by decide +kernel

def row221 : ShortRow := ⟨35585540663, [3, 4, 5, 6, 8], false, [4994226144001, 7905068663874, 7906711077912, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906710340618, 7906846737504, 7924462814592, 7905068663361, 7193249400066, 7922821137680], [519], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (33, 7), (34, 8), (35, 7), (36, 9), (37, 7), (38, 8), (40, 10), (44, 11), (68, 12), (72, 13), (76, 12), (80, 14), (84, 12), (136, 15), (140, 15), (144, 16), (145, 16), (146, 16), (147, 16), (148, 16), (149, 16), (150, 16), (160, 17), (161, 7), (162, 8), (163, 7), (164, 17), (165, 7), (166, 8), (168, 15), (172, 15), (264, 18), (288, 19), (296, 18), (320, 20), (328, 18)]⟩
def bank221 : Array TriangleSevenLiftSeed := #[liftSeeds18[15]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[24]'(by decide), liftSeeds22[11]'(by decide), liftSeeds31[29]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[2]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[13]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked221 : row221.checked bank221 = true := by decide +kernel

def row222 : ShortRow := ⟨35585540887, [4], true, [7906711077912, 7906720908336, 7922821137680, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 0), (84, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8)]⟩
def bank222 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked222 : row222.checked bank222 = true := by decide +kernel

def row223 : ShortRow := ⟨35585540895, [4], true, [7906711077400, 7906720907824, 7922821137168, 7905068663361, 7905068663874, 7908356686528], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 0), (84, 7), (144, 8), (145, 8), (146, 8), (147, 8), (148, 8), (149, 8), (150, 8)]⟩
def bank223 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked223 : row223.checked bank223 = true := by decide +kernel

def row224 : ShortRow := ⟨35585540919, [4], true, [7906711077912, 7906720908336, 7922821137680, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (84, 8), (144, 9), (145, 9), (146, 9), (147, 9), (148, 9), (149, 9), (150, 9)]⟩
def bank224 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[2]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked224 : row224.checked bank224 = true := by decide +kernel

def row225 : ShortRow := ⟨35585542671, [8], true, [5287428391696, 5854288577282, 7923955320128, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 1), (288, 2), (289, 3), (296, 2)]⟩
def bank225 : Array TriangleSevenLiftSeed := #[liftSeeds8[30]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked225 : row225.checked bank225 = true := by decide +kernel

def row226 : ShortRow := ⟨35585542679, [8], true, [4994226144001, 7922821137680, 7923955320128, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank226 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked226 : row226.checked bank226 = true := by decide +kernel

def row227 : ShortRow := ⟨35585542687, [8], true, [4994226144001, 5287428391696, 5854288577282, 7923955320128, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank227 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked227 : row227.checked bank227 = true := by decide +kernel

def row228 : ShortRow := ⟨35585542703, [8], true, [5287428391696, 5854288577282, 7193249399553, 7923955320128, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 2)]⟩
def bank228 : Array TriangleSevenLiftSeed := #[liftSeeds8[30]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked228 : row228.checked bank228 = true := by decide +kernel

def row229 : ShortRow := ⟨35585542711, [8], true, [4994226144001, 7193249400066, 7922821137680, 7923955320128, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank229 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked229 : row229.checked bank229 = true := by decide +kernel

def row230 : ShortRow := ⟨35585543703, [8], true, [4994226144001, 7922756010768, 7923955319616, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank230 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked230 : row230.checked bank230 = true := by decide +kernel

def row231 : ShortRow := ⟨35585543711, [8], true, [4994226144001, 5287428391696, 5854288577282, 7923955319616, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank231 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked231 : row231.checked bank231 = true := by decide +kernel

def row232 : ShortRow := ⟨35585543735, [8], true, [4994226144001, 7193249400066, 7922756010768, 7923955319616, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank232 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked232 : row232.checked bank232 = true := by decide +kernel

def row233 : ShortRow := ⟨35585544727, [0, 3, 4, 6, 8], false, [4994226144001, 7905068663874, 7906711077912, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906710340618, 7906846737504, 7924462814592, 7905068663361, 7486451647760], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (68, 12), (72, 13), (76, 12), (80, 14), (84, 12), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 9), (163, 9), (165, 9), (168, 18), (172, 18), (258, 20), (264, 21), (288, 22), (290, 23), (296, 21), (320, 24), (328, 21)]⟩
def bank233 : Array TriangleSevenLiftSeed := #[liftSeeds12[20]'(by decide), liftSeeds14[28]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds22[12]'(by decide), liftSeeds31[29]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds9[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide), liftSeeds10[2]'(by decide)]
theorem checked233 : row233.checked bank233 = true := by decide +kernel

def row234 : ShortRow := ⟨35585544735, [0, 1, 4, 6, 8], false, [4994226144001, 7905068663874, 7906711077400, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906710340618, 7906846736992, 7924462814080, 7905068663361, 5854288577282, 7486451647248], [519], [(3, 0), (5, 1), (6, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (34, 10), (35, 9), (37, 9), (38, 10), (68, 11), (72, 12), (76, 11), (80, 13), (84, 11), (129, 14), (130, 15), (131, 16), (133, 17), (134, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 9), (162, 10), (163, 9), (165, 9), (166, 10), (264, 20), (288, 21), (296, 20), (320, 22), (328, 20)]⟩
def bank234 : Array TriangleSevenLiftSeed := #[liftSeeds12[20]'(by decide), liftSeeds14[28]'(by decide), liftSeeds16[13]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[10]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide), liftSeeds10[2]'(by decide)]
theorem checked234 : row234.checked bank234 = true := by decide +kernel

def row235 : ShortRow := ⟨35585544759, [0, 3, 4, 6, 8], false, [4994226144001, 7905068663874, 7906711077912, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906710340618, 7906846737504, 7924462814592, 7905068663361, 7193249400066, 7486451647760], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (68, 12), (72, 13), (76, 12), (80, 14), (84, 12), (129, 15), (131, 16), (133, 17), (136, 18), (140, 18), (144, 19), (145, 19), (146, 19), (147, 19), (148, 19), (149, 19), (150, 19), (161, 9), (163, 9), (165, 9), (168, 18), (172, 18), (264, 20), (288, 21), (296, 20), (320, 22), (328, 20)]⟩
def bank235 : Array TriangleSevenLiftSeed := #[liftSeeds12[20]'(by decide), liftSeeds14[28]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds22[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked235 : row235.checked bank235 = true := by decide +kernel

def row236 : ShortRow := ⟨35585544983, [4], true, [7486451647760, 7906711077912, 7906720908336, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (84, 8), (144, 9), (145, 9), (146, 9), (147, 9), (148, 9), (149, 9), (150, 9)]⟩
def bank236 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked236 : row236.checked bank236 = true := by decide +kernel

def row237 : ShortRow := ⟨35585544991, [4], true, [7486451647248, 7906711077400, 7906720907824, 7905068663361, 7905068663874, 7908356686528], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (84, 8), (144, 9), (145, 9), (146, 9), (147, 9), (148, 9), (149, 9), (150, 9)]⟩
def bank237 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked237 : row237.checked bank237 = true := by decide +kernel

def row238 : ShortRow := ⟨35585545015, [4], true, [7486451647760, 7906711077912, 7906720908336, 7905068663361, 7905068663874, 7908356687040], [519], [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (80, 7), (84, 8), (144, 9), (145, 9), (146, 9), (147, 9), (148, 9), (149, 9), (150, 9)]⟩
def bank238 : Array TriangleSevenLiftSeed := #[liftSeeds2[2]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[23]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds6[7]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked238 : row238.checked bank238 = true := by decide +kernel

def row239 : ShortRow := ⟨35585546767, [8], true, [5287428391696, 5854288577282, 7923955320128, 7924462814080, 8053311832836, 7906710340105], [], [(256, 0), (257, 0), (264, 1), (288, 2), (289, 3), (296, 2)]⟩
def bank239 : Array TriangleSevenLiftSeed := #[liftSeeds8[30]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds21[27]'(by decide)]
theorem checked239 : row239.checked bank239 = true := by decide +kernel

def row240 : ShortRow := ⟨35585546775, [8], true, [4994226144001, 7486451647760, 7923955320128, 7924462814592, 8053311833348, 7906710340618], [], [(256, 0), (258, 1), (264, 2), (288, 3), (290, 4), (296, 2)]⟩
def bank240 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds21[28]'(by decide)]
theorem checked240 : row240.checked bank240 = true := by decide +kernel

def row241 : ShortRow := ⟨35585546783, [8], true, [4994226144001, 5287428391696, 5854288577282, 7923955320128, 7924462814080, 8053311832836], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank241 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked241 : row241.checked bank241 = true := by decide +kernel

def row242 : ShortRow := ⟨35585546799, [8], true, [5287428391696, 5854288577282, 7193249399553, 7923955320128, 7924462814080, 8053311832836], [], [(256, 0), (264, 0), (288, 1), (296, 1)]⟩
def bank242 : Array TriangleSevenLiftSeed := #[liftSeeds8[30]'(by decide), liftSeeds9[22]'(by decide)]
theorem checked242 : row242.checked bank242 = true := by decide +kernel

def row243 : ShortRow := ⟨35585546807, [8], true, [4994226144001, 7193249400066, 7486451647760, 7923955320128, 7924462814592, 8053311833348], [], [(256, 0), (264, 1), (288, 2), (296, 1)]⟩
def bank243 : Array TriangleSevenLiftSeed := #[liftSeeds8[31]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide)]
theorem checked243 : row243.checked bank243 = true := by decide +kernel

def row244 : ShortRow := ⟨35585671703, [1], true, [7613518660866, 7905068663874, 7906710340618, 7906720908336], [519], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 2), (22, 3), (34, 4), (35, 5), (38, 4), (130, 6), (131, 7), (134, 8), (146, 9), (147, 9), (150, 9), (162, 4), (163, 5), (166, 4)]⟩
def bank244 : Array TriangleSevenLiftSeed := #[liftSeeds1[0]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[30]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked244 : row244.checked bank244 = true := by decide +kernel

def row245 : ShortRow := ⟨35585671711, [0], true, [7613518660353, 7905068663361, 7906710340105, 7906720907824], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (129, 7), (131, 8), (133, 9), (145, 10), (147, 10), (149, 10), (161, 6), (163, 6), (165, 6)]⟩
def bank245 : Array TriangleSevenLiftSeed := #[liftSeeds10[13]'(by decide), liftSeeds1[0]'(by decide), liftSeeds14[11]'(by decide), liftSeeds2[17]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[1]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked245 : row245.checked bank245 = true := by decide +kernel

def row246 : ShortRow := ⟨35585671735, [1], true, [7613518660866, 7905068663874, 7906710340618, 7906720908336], [519], [(2, 0), (3, 0), (6, 0), (18, 1), (19, 2), (22, 3), (34, 4), (35, 5), (38, 4), (130, 6), (131, 7), (134, 8), (146, 9), (147, 9), (150, 9), (162, 4), (163, 5), (166, 4)]⟩
def bank246 : Array TriangleSevenLiftSeed := #[liftSeeds1[0]'(by decide), liftSeeds3[5]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[30]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[1]'(by decide), liftSeeds7[16]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[7]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked246 : row246.checked bank246 = true := by decide +kernel

def row247 : ShortRow := ⟨35586064919, [0], true, [4994226144001, 7905068663361, 7905070629409, 7906710340105], [519], [(1, 0), (3, 1), (5, 2), (17, 3), (19, 4), (21, 5), (129, 6), (131, 7), (133, 8), (145, 9), (147, 9), (149, 9)]⟩
def bank247 : Array TriangleSevenLiftSeed := #[liftSeeds0[17]'(by decide), liftSeeds1[2]'(by decide), liftSeeds1[5]'(by decide), liftSeeds2[22]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds7[3]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds0[7]'(by decide)]
theorem checked247 : row247.checked bank247 = true := by decide +kernel

def row248 : ShortRow := ⟨35568767799, [0, 3, 6, 7, 8], false, [4994226144001, 7906710340618, 7906846737504, 7486451647760, 7908356687040, 7906710340105, 7906720908336, 8053311833348, 7906711077912, 7924462814592, 7193249400066, 7339850892552], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (35, 6), (37, 6), (40, 7), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (72, 12), (76, 11), (80, 13), (81, 9), (82, 14), (83, 9), (84, 11), (85, 9), (86, 11), (129, 15), (130, 16), (131, 17), (132, 18), (133, 19), (134, 20), (136, 21), (140, 21), (144, 22), (145, 22), (146, 22), (147, 22), (148, 22), (149, 22), (150, 22), (160, 23), (161, 6), (162, 24), (163, 6), (164, 23), (165, 6), (166, 24), (168, 21), (172, 21), (288, 25), (320, 26)]⟩
def bank248 : Array TriangleSevenLiftSeed := #[liftSeeds11[30]'(by decide), liftSeeds14[2]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds22[3]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds0[5]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[11]'(by decide), liftSeeds7[25]'(by decide), liftSeeds24[29]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds8[15]'(by decide), liftSeeds21[28]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked248 : row248.checked bank248 = true := by decide +kernel

def row249 : ShortRow := ⟨35568769551, [3, 4, 5, 6, 8], false, [5287428391696, 7906710340105, 7906846736992, 5854288577282, 7908356686528, 7906720907824, 7906710340618, 8053311832836, 7906711077400, 7924462814080, 7906842559560], [519, 550], [(12, 0), (17, 1), (18, 2), (19, 2), (20, 3), (21, 3), (22, 2), (33, 4), (34, 5), (35, 4), (36, 6), (37, 4), (40, 7), (44, 7), (65, 8), (66, 9), (67, 9), (68, 10), (69, 10), (70, 9), (80, 11), (81, 12), (82, 9), (83, 9), (84, 10), (85, 10), (86, 9), (136, 13), (140, 13), (144, 14), (145, 14), (146, 14), (147, 14), (148, 14), (149, 14), (150, 14), (160, 15), (161, 4), (162, 5), (163, 4), (164, 6), (165, 4), (168, 13), (172, 13), (257, 16), (264, 17), (288, 18), (289, 4), (296, 18), (320, 19), (321, 20)]⟩
def bank249 : Array TriangleSevenLiftSeed := #[liftSeeds1[14]'(by decide), liftSeeds19[5]'(by decide), liftSeeds2[31]'(by decide), liftSeeds19[18]'(by decide), liftSeeds21[27]'(by decide), liftSeeds4[13]'(by decide), liftSeeds4[16]'(by decide), liftSeeds21[31]'(by decide), liftSeeds22[26]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[5]'(by decide), liftSeeds23[27]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds25[9]'(by decide), liftSeeds26[22]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[13]'(by decide), liftSeeds33[4]'(by decide)]
theorem checked249 : row249.checked bank249 = true := by decide +kernel

def row250 : ShortRow := ⟨35568769559, [3, 4, 6, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7906711077912, 7924462814592, 7906842559560], [519, 550], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (40, 7), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (80, 12), (81, 9), (82, 13), (83, 9), (84, 11), (85, 9), (86, 11), (129, 14), (130, 15), (131, 16), (132, 17), (133, 18), (134, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (160, 22), (161, 23), (162, 24), (163, 23), (164, 22), (165, 23), (168, 20), (172, 20), (258, 25), (264, 26), (288, 27), (290, 24), (296, 26), (320, 28), (322, 25)]⟩
def bank250 : Array TriangleSevenLiftSeed := #[liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds22[4]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds9[6]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked250 : row250.checked bank250 = true := by decide +kernel

def row251 : ShortRow := ⟨35568769567, [0, 3, 4, 6, 8], false, [4994226144001, 7906710340618, 7906720907824, 7908356686528, 8053311832836, 7906710340105, 7906846736992, 5287428391696, 7906711077400, 7924462814080, 5854288577282, 7906842559560], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (33, 9), (35, 9), (37, 9), (40, 10), (44, 11), (65, 12), (66, 13), (67, 12), (68, 14), (69, 12), (70, 14), (80, 15), (81, 12), (82, 13), (83, 12), (84, 14), (85, 12), (86, 14), (129, 16), (131, 17), (133, 18), (136, 19), (140, 19), (144, 20), (145, 20), (146, 20), (147, 20), (148, 20), (149, 20), (150, 20), (161, 9), (163, 9), (165, 9), (168, 19), (172, 19), (264, 21), (288, 22), (296, 21), (320, 23)]⟩
def bank251 : Array TriangleSevenLiftSeed := #[liftSeeds28[24]'(by decide), liftSeeds13[28]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[31]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds33[19]'(by decide), liftSeeds9[22]'(by decide), liftSeeds9[28]'(by decide)]
theorem checked251 : row251.checked bank251 = true := by decide +kernel

def row252 : ShortRow := ⟨35568769583, [0, 3, 4, 6, 8], false, [5287428391696, 7906710340105, 7906846736992, 5854288577282, 7908356686528, 7906720907824, 7906710340618, 8053311832836, 7906711077400, 7924462814080, 7193249399553, 7906842559560], [519], [(3, 0), (5, 1), (12, 2), (17, 3), (18, 4), (19, 4), (20, 5), (21, 5), (22, 4), (33, 6), (35, 6), (37, 6), (40, 7), (44, 7), (65, 8), (66, 9), (67, 9), (68, 10), (69, 10), (70, 9), (80, 11), (81, 12), (82, 9), (83, 9), (84, 10), (85, 10), (86, 9), (129, 13), (131, 13), (133, 13), (136, 14), (140, 14), (144, 15), (145, 15), (146, 15), (147, 15), (148, 15), (149, 15), (150, 15), (161, 6), (163, 6), (165, 6), (168, 14), (172, 14), (264, 16), (288, 17), (296, 17), (320, 18)]⟩
def bank252 : Array TriangleSevenLiftSeed := #[liftSeeds28[24]'(by decide), liftSeeds13[29]'(by decide), liftSeeds1[14]'(by decide), liftSeeds19[5]'(by decide), liftSeeds2[31]'(by decide), liftSeeds19[18]'(by decide), liftSeeds21[27]'(by decide), liftSeeds21[31]'(by decide), liftSeeds22[26]'(by decide), liftSeeds5[16]'(by decide), liftSeeds23[9]'(by decide), liftSeeds6[5]'(by decide), liftSeeds23[27]'(by decide), liftSeeds24[14]'(by decide), liftSeeds32[17]'(by decide), liftSeeds8[11]'(by decide), liftSeeds9[18]'(by decide), liftSeeds9[22]'(by decide), liftSeeds27[18]'(by decide)]
theorem checked252 : row252.checked bank252 = true := by decide +kernel

def row253 : ShortRow := ⟨35568769591, [3, 4, 6, 7, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7906711077912, 7924462814592, 7193249400066, 7906842559560], [519, 550], [(12, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (40, 7), (44, 8), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (80, 12), (81, 9), (82, 13), (83, 9), (84, 11), (85, 9), (86, 11), (129, 14), (130, 15), (131, 16), (132, 17), (133, 18), (134, 19), (136, 20), (140, 20), (144, 21), (145, 21), (146, 21), (147, 21), (148, 21), (149, 21), (150, 21), (160, 22), (161, 23), (162, 24), (163, 23), (164, 22), (165, 23), (168, 20), (172, 20), (264, 25), (288, 26), (296, 25), (320, 27)]⟩
def bank253 : Array TriangleSevenLiftSeed := #[liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds19[15]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[16]'(by decide), liftSeeds3[29]'(by decide), liftSeeds3[30]'(by decide), liftSeeds22[0]'(by decide), liftSeeds31[29]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[13]'(by decide), liftSeeds7[25]'(by decide), liftSeeds7[27]'(by decide), liftSeeds8[6]'(by decide), liftSeeds8[7]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds33[19]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[24]'(by decide)]
theorem checked253 : row253.checked bank253 = true := by decide +kernel

def row254 : ShortRow := ⟨35568769687, [0, 3, 5, 6, 8], false, [4994226144001, 7906710340618, 7906720908336, 7908356687040, 8053311833348, 7906710340105, 7906846737504, 7486451647760, 7906711077912, 7906720785448, 7924462814592, 7906842559560, 7486451524872], [519, 550], [(3, 0), (5, 1), (12, 2), (17, 3), (19, 4), (21, 5), (33, 6), (34, 7), (35, 6), (36, 8), (37, 6), (65, 9), (66, 10), (67, 9), (68, 11), (69, 9), (70, 11), (80, 12), (81, 9), (82, 13), (83, 9), (84, 11), (85, 9), (86, 11), (129, 14), (131, 15), (133, 16), (136, 17), (140, 17), (145, 18), (147, 18), (149, 18), (160, 19), (161, 6), (162, 7), (163, 6), (164, 19), (165, 6), (258, 20), (288, 21), (290, 7), (320, 22), (322, 20)]⟩
def bank254 : Array TriangleSevenLiftSeed := #[liftSeeds11[27]'(by decide), liftSeeds13[30]'(by decide), liftSeeds1[16]'(by decide), liftSeeds2[14]'(by decide), liftSeeds3[14]'(by decide), liftSeeds3[29]'(by decide), liftSeeds0[1]'(by decide), liftSeeds21[28]'(by decide), liftSeeds4[15]'(by decide), liftSeeds0[3]'(by decide), liftSeeds5[20]'(by decide), liftSeeds23[8]'(by decide), liftSeeds6[7]'(by decide), liftSeeds6[16]'(by decide), liftSeeds6[30]'(by decide), liftSeeds7[25]'(by decide), liftSeeds8[6]'(by decide), liftSeeds32[13]'(by decide), liftSeeds0[7]'(by decide), liftSeeds25[10]'(by decide), liftSeeds9[6]'(by decide), liftSeeds0[10]'(by decide), liftSeeds9[25]'(by decide)]
theorem checked254 : row254.checked bank254 = true := by decide +kernel

end RamseyC11.CliqueProfiles.SevenBitmap
end
